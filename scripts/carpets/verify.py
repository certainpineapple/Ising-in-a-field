"""Recompute in a temporary directory, compare immutable bundled records."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent

def read(root,name):
    return json.loads((root/'data'/name).read_text(encoding='utf-8'))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true',help='repeat periodic signs through level 6')
    p.add_argument('--build',action='store_true',help='rerun witness construction with numpy')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="ising-dim-") as temp:
        work=Path(temp)
        shutil.copytree(ROOT/'code',work/'code',ignore=shutil.ignore_patterns('__pycache__'))
        (work/'data').mkdir()
        for name in ('dual_vector.gz','dual.json'):
            shutil.copyfile(ROOT/'data'/name,work/'data'/name)
        def run(name,opts=()):
            print('Running',name,*opts,flush=True)
            subprocess.run([sys.executable,'-B',str(work/'code'/name),*opts],cwd=work,check=True)
        for name in ('enumerate4','recurrence','intervals','pairs','independent'):
            run(name+'.py')
        run('dual.py',['--build'] if args.build else [])
        run('periodic.py',[] if args.full else ['--max-level','4'])
        for file in ('carpet_coefficients.json','recurrence.json','intervals.json',
                     'pairs.json','independent.json','dual.json'):
            if read(work,file)!=read(ROOT,file):
                raise ArithmeticError(('data mismatch',file))
        records=read(ROOT,'periodic.json')
        out=read(work,'periodic.json' if args.full else 'periodic_partial.json')
        if out!=[v for v in records if args.full or v['level']<=4]:
            raise ArithmeticError('periodic mismatch')
        if len(records)!=10 or any(v['min_abs_pivot_times_scale']<=0 for v in records):
            raise ArithmeticError('missing periodic data')
        hi=records[-1]
        if not (hi['level']==6 and hi['sign']==1 and F(hi['t'])==F(2339,4000)
                and hi['edges']==419722 and hi['vertices']==262144):
            raise ArithmeticError('high endpoint')
        lo=read(ROOT,'dual.json')[-1]
        if not (lo['ok'] and F(lo['q'])==F(189,1000) and F(lo['ratio'])<1):
            raise ArithmeticError('low endpoint')
        print('PASS. Periodic signs recomputed through level',6 if args.full else 4)
        if not args.full:
            print('Levels 5 and 6 checked as records only. Use --full to recompute both.')

if __name__=='__main__':
    main()
