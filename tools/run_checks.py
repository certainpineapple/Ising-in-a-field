"""Offline numerical checks. Original inputs are immutable. Generated data stay in a fresh directory."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib,sys,tempfile,subprocess,json,shutil,platform,importlib.metadata as md
P=Path(__file__).resolve().parents[1]
T=P/'tmp';T.mkdir(exist_ok=True)
W=Path(tempfile.mkdtemp(dir=T,prefix='check-'))
shutil.copytree(P/'checks',W/'checks',ignore=shutil.ignore_patterns('__pycache__'))
outputs=['covers/checks.json','covers/interpolation.json','interval/bounds.json','interval/results.json','rings/increments.json']
for filename in outputs:
    (W/'checks'/filename).unlink(missing_ok=True)
(W/'papers/interval').mkdir(parents=True)
shutil.copyfile(P/'papers/interval/rates.tex',W/'papers/interval/rates.tex')
jobs={d.name:sorted(f.name for f in d.glob('*.py')) for d in (P/'checks').iterdir() if d.is_dir()}
jobs['interval']=['generate.py','verify.py','four.py','crosscheck.py']
def work(task):
    res=[]
    for code in jobs[task]:
        path=W/'checks'/task/code
        r=subprocess.run([sys.executable,'-B','-X','utf8',code],cwd=path.parent,capture_output=True)
        print(task,code,r.returncode,flush=True)
        res.append(dict(test=task+'/'+code,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),exit=r.returncode,
                        stdout=r.stdout.decode('utf8',errors='replace'),stderr=r.stderr.decode('utf8',errors='replace')))
    return res
(P/'logs').mkdir(exist_ok=True)
with ThreadPoolExecutor(max_workers=3) as pool:
    results=sum(pool.map(work,sorted(jobs)),[])
report={'python':platform.python_version(),'packages':{k:md.version(k) for k in ('sympy','mpmath','numpy')},'results':results}
(P/'logs/checks.json').write_text(json.dumps(report,ensure_ascii=False,indent=2),encoding='utf8')
for t in results:
    if t['exit']:print(t['test'],t['stderr'][-950:]);sys.exit(1)
for f in (P/'checks').glob('*/*.json'):
    def data(f):
        a=json.loads(f.read_text(encoding='utf-8'))
        return a
    if data(f)!=data(W/f.relative_to(P)):
        raise ValueError('Changed data in '+str(f))
print('OK. All',len(results),'scripts and saved JSON outputs verified.')
