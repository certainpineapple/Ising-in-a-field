"""Build selected bilingual manuscripts in clean output folders. Python 3.10+, XeLaTeX."""
import hashlib,re, subprocess, shutil, sys, tempfile,json,collections
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
BASE=Path(__file__).resolve().parents[1]
OUT=BASE/'output/pdf'
TMP=BASE/'tmp/pdfs'
OUT.mkdir(exist_ok=True,parents=True)
TMP.mkdir(exist_ok=True,parents=True)
def source_hash(path):
    h=hashlib.sha256()
    for p in sorted(t for t in path.rglob('*') if t.suffix in ['.tex','.bst','.bib','.cls','.sty','.png','.jpg','.eps','.tikz'] and (t.parent==path or t.relative_to(path).parts[0] in ['fig','img','figures','src','data','figs','plots','sections'])):
        h.update(p.relative_to(path).as_posix().encode()); h.update(p.read_bytes())
    return h.hexdigest()
def compile_edition(job):
    name,lang=job
    stem=name+'-'+lang
    signature=source_hash(BASE/'papers'/name)
    work=Path(tempfile.mkdtemp(dir=TMP,prefix=stem+'-'))
    for f in (BASE/'papers'/name).iterdir():
        if f.is_file() and f.suffix in ['.tex','.bst','.bib','.cls','.sty','.png','.jpg','.eps','.tikz']:shutil.copy2(f,work/f.name)
        if f.is_dir() and f.name in ['fig','img','figures','src','data','figs','plots','sections']:shutil.copytree(f,work/f.name)
    src=(work/(lang+'.tex')).read_text(encoding='utf8')
    (work/(stem+'.tex')).write_text(src,encoding='utf8')
    cmd=['xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','-file-line-error',stem+'.tex']
    def run(args):
        r=subprocess.run(args,cwd=work,capture_output=True)
        if r.returncode!=0:
            print(stem,'FAILED',work, (r.stdout+r.stderr).decode('utf8',errors='replace')[-1120:],flush=True)
            raise RuntimeError(stem)
    run(cmd)
    if r'\bibdata{' in (work/(stem+'.aux')).read_text(encoding='utf8',errors='replace'):run(['bibtex',stem])
    for i in range(3):
        old=(work/(stem+'.aux')).read_bytes()
        run(cmd)
        if old==(work/(stem+'.aux')).read_bytes() and i>=1:break
    log=(work/(stem+'.log')).read_text(encoding='utf8',errors='replace')
    aux=(work/(stem+'.aux')).read_text(encoding='utf8',errors='replace')
    warnings=[l for l in log.splitlines() if re.search(r'Overfull|undefined|multiply defined|Missing character|LaTeX Warning|Rerun to get',l)]
    if warnings:raise RuntimeError((stem,work,warnings[:6]))
    dst=OUT/(stem+'.pdf')
    shutil.copyfile(work/dst.name,dst)
    print(stem,dst.stat().st_size,'bytes, warnings',len(warnings),warnings[:5],flush=True)
    return {'name':stem,'source':signature,'sha256':hashlib.sha256(dst.read_bytes()).hexdigest(),'order':re.findall(r'\\contentsline\s*\{(section|subsection|subsubsection)\}.*?\\numberline\s*\{([\d.]+)\}',aux),'bytes':dst.stat().st_size,'warnings':warnings,'labels':re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}',aux),'cites':sorted(set(re.findall(r'\\citation\{([^}]+)\}',aux))),'keys':re.findall(r'\\bibcite\{([^}]+)\}',aux)}
if __name__=='__main__':
    names=sys.argv[1:] or sorted(d.name for d in (BASE/'papers').iterdir() if (d/'main.tex').exists())
    (BASE/'logs').mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        for obj in pool.map(compile_edition,[(p,l) for p in names for l in ['en','zh']]):
            (BASE/'logs'/(obj['name']+'-build.json')).write_text(json.dumps(obj,ensure_ascii=False,indent=1),encoding='utf8')
