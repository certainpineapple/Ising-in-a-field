"""Bind the two reader editions. Each article retains its own pages and all its references."""
import csv
from pathlib import Path
import pymupdf as pdf
import collections,sys,subprocess,tempfile,hashlib,json,re
groups={
'A':('强场级数与临界点','High-field series and the critical point'),
'B':('图的几何与相变','Geometry and phase transitions'),
'C':('关联衰减与转移谱','Correlations and transfer spectra'),
'D':('零点与临界涨落','Zeros and critical fluctuations'),
'E':('关联矩阵与边界信息','Correlation matrices and boundary data')}
credit='prepared by Xiang-Jian Hou with advice from Ying-Hai Wu'
P=Path(__file__).resolve().parents[1]
with (P/'catalogue/papers.tsv').open(encoding='utf-8-sig') as src:
    papers=list(csv.DictReader(src,delimiter='\t'))
out=P/'output/pdf'
stage=P/'tmp/pdfs'
preview=stage/'previews'
def code(i):
    return papers[i]['专题']+str(i+1).zfill(2)
def front(lang,starts,tmp,guide=False):
    zh=lang=='zh'
    def tr(z,e):return z if zh else e
    s=[r"""\documentclass[a4paper]{article}
\usepackage[margin=0pt]{geometry}
\usepackage{fontspec,xcolor,tikz}
\setmainfont{TeX Gyre Termes}
\setsansfont{TeX Gyre Heros}
\definecolor{paper}{HTML}{F6F5EE}
\definecolor{ink}{HTML}{112F40}
\definecolor{deep}{HTML}{0A524F}
\definecolor{leaf}{HTML}{147B69}
\definecolor{light}{HTML}{B6DAD1}
\definecolor{ash}{HTML}{455E63}
\definecolor{rule}{HTML}{C5D2CB}
\definecolor{bronze}{HTML}{AA4F30}
\pagestyle{empty}
\newcommand{\sheet}{\null\begin{tikzpicture}[remember picture,overlay]
\begin{scope}[shift={(current page.north west)},x=1bp,y=-1bp]}
\newcommand{\finish}{\end{scope}\end{tikzpicture}}
"""]
    if zh:s.append(r"""\IfFontExistsTF{Noto Sans CJK SC}{\newfontfamily\zhfont{Noto Sans CJK SC}}{\newfontfamily\zhfont{Microsoft YaHei}}
\IfFontExistsTF{Noto Serif CJK SC}{\newfontfamily\zhtitle{Noto Serif CJK SC}}{\newfontfamily\zhtitle{SimSun}[BoldFont=SimHei]}""")
    s.append(r'\begin{document}\sheet')
    def title(x,y,txt,size,font='sf',col='ink',right=False,bold=False):
        family={'sf':r'\sffamily','rm':r'\rmfamily','local':tr(r'\zhfont',r'\sffamily'),'serif':tr(r'\zhtitle',r'\rmfamily')}[font]
        style=family+(r'\bfseries' if bold else '')
        s.append(r'\node[anchor=base '+('east'if right else 'west')+',inner sep=0pt,text='+col+'] at ('+str(x)+','+str(y)+r') {'+style+r'\fontsize{'+str(size)+'bp}{'+str(size*1.2)+'bp}'+r'\selectfont '+txt+'};')
    def box(x,y,w,h,col):
        s.append(r'\fill['+col+'] ('+str(x)+','+str(y)+') rectangle ('+str(x+w)+','+str(y+h)+');')
    links=[]
    def go(p,x,y,w,h,t):links.append((p,pdf.Rect(x,y,x+w,y+h),t))
    box(0,0,596,843,'paper')
    box(0,0,596,10,'leaf')
    title(51,59,'STATISTICAL MECHANICS',9,col='leaf',bold=True)
    title(544,59,'20 DEC 2026',9,col='ash',right=True)
    box(51,78,493,.55,'rule')
    title(49,158,tr('Ising 模型研究','The Ising Model'),tr(46,59),'serif',bold=True)
    title(51,194,tr('级数、几何与临界现象','Series, geometry and critical phenomena'),tr(18,22),'serif','deep')
    box(51,238,493,260,'ink')
    def carpet(x,y,w,n):
        a=w/3
        if not n:return
        for i in range(3):
            for j in range(3):
                if i==1 and j==1:box(x+a*i,y+a*j,a,a,'ink')
                else:carpet(x+a*i,y+a*j,a,n-1)
    box(295,260,216,216,'light')
    carpet(295,260,216,3)
    box(367,332,72,72,'bronze')
    box(375,340,56,56,'ink')
    title(77,307,str(len(papers)),44,'rm','paper')
    title(78,335,tr('篇研究论文','research papers'),tr(13,16),'local','light')
    title(78,393,tr('中文导读','Reading guide') if guide else tr('中文合订本','English edition'),14,'local','paper',bold=True)
    title(78,418,tr('供审阅的研究稿','Manuscripts for review'),11,'local','light')
    title(78,463,tr('点击下方专题进入目录','Select a topic below'),9.6,'local','light')
    for j,(g,pair) in enumerate(groups.items()):
        y=543+37*j
        f=next(i for i,r in enumerate(papers) if r['专题']==g)
        title(51,y,g,11,col='bronze',bold=True)
        title(86,y,tr(*pair),tr(13,15.5),'serif','ink')
        title(544,y,str(starts[f]+1),11,'sf','deep',right=True)
        box(51,y+11,493,.45,'rule')
        go(0,50,y-21,495,32,1+int(j>=2))
    title(51,771,credit,11,'rm','ash')
    title(544,771,tr('中文','EN'),9,'local','deep',right=True,bold=True)
    s.append(r'\finish')
    for t in range(2):
        s.append(r'\newpage\sheet')
        idx=t+1
        title(49,64,tr('目 录','Contents'),tr(24,30),'serif',bold=True)
        title(544,61,f'0{idx}  /  02',10,col='leaf',right=True,bold=True)
        go(idx,480,37,65,36,3-idx)
        box(51,80,493,.8,'deep')
        y=113 if t==0 else 109
        for g in ('AB','CDE')[t]:
            title(51,y,g,11,'sf','bronze',bold=True)
            title(89,y,tr(*groups[g]),tr(13,14),'local','deep',bold=True)
            y+=35 if t==0 else 27
            for i,r in enumerate(papers):
                if r['专题']!=g:continue
                title(51,y,code(i),9,'sf','ash')
                title(89,y,r[tr('中文短题','英文短题')],tr(12.4,13.8),'serif','ink')
                title(89,y+16,r[tr('导读','英文导读')],tr(9.35,9.4),'local','ash')
                title(544,y,str(starts[i]+1),11,'sf','leaf',right=True,bold=True)
                go(idx,48,y-15,499,36,starts[i])
                box(89,y+23,455,.38,'rule')
                y+=49 if t==0 else 43
            y+=14 if t==0 else 10
        assert y<790,y
        box(51,776,493,.5,'rule')
        title(51,797,tr('点击篇名在 GitHub 阅读单篇，右侧为合订本页码。','Titles open papers on GitHub. Page numbers refer to the collected volume.') if guide else tr('点击篇名跳转，点击正文页脚返回目录。','Select a title to open a paper. Its footer returns here.'),9,'local','ash')
        title(544,797,tr('下一页' if not t else '上一页','Next page' if not t else 'Previous page'),9.6,'local','deep',right=True,bold=True)
        go(idx,457,779,90,29,3-idx)
        s.append(r'\finish')
    s.append(r'\end{document}')
    (tmp/'start.tex').write_text('\n'.join(s),encoding='utf8')
    for _ in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','start.tex'],cwd=tmp,capture_output=True)
        if run.returncode:
            print(run.stdout.decode('utf8','replace')[-1500:]);raise RuntimeError(tmp)
    log=(tmp/'start.log').read_text(encoding='utf8',errors='replace')
    assert 'Missing character' not in log and 'Overfull' not in log,[k for k in log.splitlines()if 'Missing character' in k or 'Overfull'in k][:5]
    return tmp/'start.pdf',links
def digest(file):return hashlib.sha256(file.read_bytes()).hexdigest()

def guide(lang,starts):
    directory=out/'overview'
    directory.mkdir(exist_ok=True)
    tmp=Path(tempfile.mkdtemp(dir=stage,prefix='guide-'+lang))
    src,links=front(lang,starts,tmp,guide=True)
    title='Ising 模型研究导读' if lang=='zh' else 'The Ising Model: reading guide'
    base='https://github.com/certainpineapple/Ising-in-a-field/blob/main/output/pdf/'
    target=directory/f'Ising-results-{lang}.pdf'
    with pdf.open(src) as book:
        assert len(book)==3
        for page,rect,to in links:
            if to<3:
                book[page].insert_link(dict(kind=pdf.LINK_GOTO, page=to, to=pdf.Point(0,0), **{'from': rect}))
            else:
                slug=papers[starts.index(to)]['稿号']
                book[page].insert_link(dict(kind=pdf.LINK_URI, uri=base+slug+'-'+lang+'.pdf', **{'from': rect}))
        book.set_metadata({'title':title,'author':''})
        book.set_toc([[1,title,1],[1,'A – B',2],[1,'C – E',3]])
        book.save(target,deflate=True,garbage=3)
    with pdf.open(target) as g:
        assert [a['uri'] for p in g for a in p.get_links() if a['kind']==pdf.LINK_URI]==[base+r['稿号']+'-'+lang+'.pdf' for r in papers]
        for pg in g:
            pg.get_pixmap(matrix=pdf.Matrix(1.4,1.4)).save(preview/f'guide-{lang}-{pg.number}.png')

def make(lang):
    zh=lang=='zh'
    preview.mkdir(parents=True,exist_ok=True)
    tmp=Path(tempfile.mkdtemp(dir=stage,prefix='reader-'+lang))
    starts=[];files=[];n=3
    for r in papers:
        f=out/(r['稿号']+'-'+lang+'.pdf');files.append(f)
        starts.append(n)
        with pdf.open(f) as art:n+=len(art)
    (P/'logs').mkdir(exist_ok=True)
    guide(lang,starts)
    frontfile,links=front(lang,starts,tmp)
    d=pdf.open()
    with pdf.open(frontfile) as f:
        assert len(f)==3
        d.insert_pdf(f,links=False)
    title='Ising 模型研究' if zh else 'The Ising Model'
    toc=[[1,title,1],[1,'目录' if zh else 'Contents',2]]
    heights=[];url=collections.Counter();local=0;tocgroup=None;log=[]
    for k,(r,f,start) in enumerate(zip(papers,files,starts)):
        g=r['专题']
        if g!=tocgroup:tocgroup=g;toc.append([1,g+'    '+groups[g][0 if zh else 1],start+1])
        toc.append([2,code(k)+'    '+r['中文短题' if zh else '英文短题'],start+1])
        with pdf.open(f) as doc:
            assert len(d)==start
            d.insert_pdf(doc,links=False)
            for lvl,sec,num in doc.get_toc():
                assert num>0
                toc.append([lvl+2,sec,start+num])
            log.append(dict(article=r['稿号'],begin=start+1,end=start+len(doc),sha256=digest(f)))
            for ix,page in enumerate(doc):
                dst=d[start+ix]
                w,h=dst.rect.width,dst.rect.height
                text=code(k)+'     /     '+str(start+ix+1)
                dst.insert_text((w-107,h-30),text,fontname='helv',fontsize=8,color=(.19,.37,.39))
                links.append((start+ix,pdf.Rect(w-122,h-45,w-48,h-17),1 if g in 'AB' else 2))
                for a in page.get_links():
                    if a['kind']==2:
                        dst.insert_link({'kind':2,'uri':a['uri'],'from':a['from']})
                        url[a['uri']]+=1
                    else:
                        assert a['kind'] in (1,4) and 0<=a['page']<len(doc),a
                        b=a['to']
                        if a['kind']==4:b=pdf.Point(b.x,max(0,doc[a['page']].rect.height-b.y))
                        assert 0<=b.y<=h
                        dst.insert_link({'kind':1,'page':start+a['page'],'to':b,'from':a['from']})
                        local+=1
    for p,area,dest in links:d[p].insert_link({'kind':1,'page':dest,'from':area,'to':pdf.Point(0,0)})
    d.set_toc(toc,collapse=2)
    d.set_metadata({'title':title,'subject':'Research manuscripts for review, 20 December 2026','author':''})
    final=out/f'Ising-{lang}.pdf'
    d.save(final,garbage=3,deflate=True);d.close()
    with pdf.open(final) as d:
        assert len(d)==n and not d.metadata['author'] and len(d.get_toc())==len(toc)
        got=collections.Counter();internal=0
        for i,p in enumerate(d):
            if i<3:
                p.get_pixmap(matrix=pdf.Matrix(1.45,1.45)).save(preview/f'book-{lang}-{i}.png')
                assert '\ufffd' not in p.get_text()
            for a in p.get_links():
                if a['kind']==2:got[a['uri']]+=1;continue
                assert a['kind']==1 and 0<=a['page']<n
                internal+=1
                if i>=3 and a['page']>=3:
                    start=next(v for v in log if v['begin']<=i+1<=v['end'])
                    assert start['begin']<=a['page']+1<=start['end']
        assert got==url and internal==local+len(links),(got-url,url-got,internal,local+len(links))
        for k,rec in enumerate(log):
            with pdf.open(files[k]) as doc:
                for j,page in enumerate(doc):
                    b=d[starts[k]+j]
                    assert page.get_text().strip() in b.get_text()
                    baseline=[(l['page']+starts[k],round(l['from'].y0,1)) for l in page.get_links()if l['kind']!=2]
                    actual=[(l['page'],round(l['from'].y0,1)) for l in b.get_links() if l['kind']==1 and l['page']>=3]
                    assert baseline==actual,(k,j)
        result=dict(pages=n,bookmarks=len(toc),internal=internal,article_links=local,external=sum(got.values()),sha256=digest(final),articles=log)
        print(lang,n,'pages',internal,'internal',sum(got.values()),'URI links',len(toc),'bookmarks',flush=True)
        (P/'logs'/f'volume-{lang}.json').write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding='utf8')
if __name__=='__main__':
    for lang in sys.argv[1:] or ['zh','en']:make(lang)
