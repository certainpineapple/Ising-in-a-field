"""Run the mathematical examples in isolation with the Python standard library."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,subprocess,shutil,json,argparse
def run(script,*args):
    print('Running',script,*args,flush=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(script),*args],check=True)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true',help='recompute all periodic signs, up to level 6')
    parser.add_argument('--build',action='store_true',help='reconstruct the vector with NumPy before the exact integer test')
    parser.add_argument('--examples',action='store_true',help='skip fixed-carpet tests (verify.py)')
    a=parser.parse_args()
    here=Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="frame-lattice-") as t:
        d=Path(t)/'hypercubic'
        shutil.copytree(here/'hypercubic',d)
        run(d/'check.py')
        get=lambda file:json.loads(file.read_text(encoding='utf8'))
        old=get(here/'hypercubic'/'results.json')
        new=get(d/'results.json')
        for key in ('R','axes','reference_sha256'):
            if old[key]!=new[key]:raise ArithmeticError(key)
        for k,row in old['rows'].items():
            for field in ('D','P'):
                if row[field]!=new['rows'][k][field]:raise ArithmeticError((k,field))
        run(d/'pressure_interval.py')
        run(d/'pair_3d.py')
    run(here/'check_lanes.py')
    run(here/'check_bridge.py')
    if not a.examples:
        flags=(['--full'] if a.full else [])+(['--build'] if a.build else [])
        run(here/'verify.py',*flags)
    print('PASS. All requested finite checks finished.')
if __name__=='__main__':main()
