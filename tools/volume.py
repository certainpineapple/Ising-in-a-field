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
CONTENTS = ('A','B','CD','E')
FRONT = 1+len(CONTENTS)
TOC_PAGE = {g: i for i, group in enumerate(CONTENTS,1) for g in group}
assert ''.join(CONTENTS) == ''.join(groups)

def code(i):
    return papers[i]['编号']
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
    def title(x,y,txt,size,font='sf',col='ink',right=False,bold=False,center=False):
        family={'sf':r'\sffamily','rm':r'\rmfamily','local':tr(r'\zhfont',r'\sffamily'),'serif':tr(r'\zhtitle',r'\rmfamily')}[font]
        style=family+(r'\bfseries' if bold else '')
        s.append(r'\node[anchor=base'+('' if center else ' east' if right else ' west')+',inner sep=0pt,text='+col+'] at ('+str(x)+','+str(y)+r') {'+style+r'\fontsize{'+str(size)+'bp}{'+str(size*1.2)+'bp}'+r'\selectfont '+txt+'};')
    def box(x,y,w,h,col):
        s.append(r'\fill['+col+'] ('+str(x)+','+str(y)+') rectangle ('+str(x+w)+','+str(y+h)+');')
    links=[]
    def go(p,x,y,w,h,t):links.append((p,pdf.Rect(x,y,x+w,y+h),t))
    box(0,0,596,843,'paper')
    box(0,0,596,10,'leaf')
    title(51,59,'STATISTICAL MECHANICS',9,col='leaf',bold=True)
    title(544,59,'26 DEC 2026',9,col='ash',right=True)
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
        go(0,50,y-21,495,32,TOC_PAGE[g])
    title(51,771,credit,11,'rm','ash')
    title(544,771,tr('中文','EN'),9,'local','deep',right=True,bold=True)
    s.append(r'\finish')
    for idx, topics in enumerate(CONTENTS,1):
        s.append(r'\newpage\sheet')
        title(49,64,tr('目 录','Contents'),tr(24,30),'serif',bold=True)
        # Tabs mirror the four destinations, including the joint C and D page.
        for dest, label in enumerate(CONTENTS,1):
            x=366+46*(dest-1)
            box(x,41,40,25,'deep' if dest==idx else 'paper')
            title(x+20,58.5,label[0] if len(label)==1 else 'C + D',10.5,'sf',
                  'paper' if dest==idx else 'deep',bold=True,center=True)
            if dest!=idx:go(idx,x,40,40,26,dest)
        box(51,80,493,.8,'deep')
        count=sum(r['专题'] in topics for r in papers)
        step=min(76,(631-40*(len(topics)-1))//count)
        assert step>=45
        y=119
        for g in topics:
            title(51,y,g,12,'sf','bronze',bold=True)
            title(89,y,tr(*groups[g]),tr(15,16),'local','deep',bold=True)
            y+=38
            for i,r in enumerate(papers):
                if r['专题']!=g:continue
                title(51,y,code(i),10,'sf','ash')
                title(89,y,r[tr('中文短题','英文短题')],tr(13.1,14.4),'serif','ink')
                title(89,y+20,r[tr('导读','英文导读')],tr(10,10.1),'local','ash')
                title(544,y,str(starts[i]+1),11,'sf','leaf',right=True,bold=True)
                go(idx,48,y-16,499,43,starts[i])
                box(89,y+30,455,.38,'rule')
                y+=step
            y+=11
        assert y-step+19<771,y
        box(51,776,493,.5,'rule')
        title(51,797,tr('点击篇名在 GitHub 阅读单篇，右侧为合订本页码。','Titles open papers on GitHub. Page numbers refer to the collected volume.') if guide else tr('点击篇名跳转，点击正文页脚返回目录。','Select a title to open a paper. Its footer returns here.'),9,'local','ash')
        title(544,797,tr('返回封面','Cover'),9.6,'local','deep',right=True,bold=True)
        go(idx,477,779,70,29,0)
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
        assert len(book)==FRONT
        for page,rect,to in links:
            if to<FRONT:
                book[page].insert_link(dict(kind=pdf.LINK_GOTO, page=to, to=pdf.Point(0,0), **{'from': rect}))
            else:
                slug=papers[starts.index(to)]['稿号']
                book[page].insert_link(dict(kind=pdf.LINK_URI, uri=base+slug+'-'+lang+'.pdf', **{'from': rect}))
        book.set_metadata({'title':title,'author':''})
        book.set_toc([[1,title,1]]+[[1,' + '.join(item),i+2] for i,item in enumerate(CONTENTS)])
        book.save(target,deflate=True,garbage=3)
    with pdf.open(target) as g:
        assert [a['uri'] for p in g for a in p.get_links() if a['kind']==pdf.LINK_URI]==[base+r['稿号']+'-'+lang+'.pdf' for r in papers]
        for pg in g:
            pg.get_pixmap(matrix=pdf.Matrix(1.4,1.4)).save(preview/f'guide-{lang}-{pg.number}.png')

def make(lang):
    zh=lang=='zh'
    preview.mkdir(parents=True,exist_ok=True)
    tmp=Path(tempfile.mkdtemp(dir=stage,prefix='reader-'+lang))
    starts=[];files=[];n=FRONT
    for r in papers:
        f=out/(r['稿号']+'-'+lang+'.pdf');files.append(f)
        starts.append(n)
        with pdf.open(f) as art:n+=len(art)
    (P/'logs').mkdir(exist_ok=True)
    guide(lang,starts)
    frontfile,links=front(lang,starts,tmp)
    d=pdf.open()
    with pdf.open(frontfile) as f:
        assert len(f)==FRONT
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
                links.append((start+ix,pdf.Rect(w-122,h-45,w-48,h-17),TOC_PAGE[g]))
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
    d.set_metadata({'title':title,'subject':'Research manuscripts for review, 26 December 2026','author':''})
    final=out/f'Ising-{lang}.pdf'
    d.save(final,garbage=3,deflate=True);d.close()
    with pdf.open(final) as d:
        assert len(d)==n and not d.metadata['author'] and len(d.get_toc())==len(toc)
        got=collections.Counter();internal=0
        for i,p in enumerate(d):
            if i<FRONT:
                p.get_pixmap(matrix=pdf.Matrix(1.45,1.45)).save(preview/f'book-{lang}-{i}.png')
                assert '\ufffd' not in p.get_text()
            for a in p.get_links():
                if a['kind']==2:got[a['uri']]+=1;continue
                assert a['kind']==1 and 0<=a['page']<n
                internal+=1
                if i>=FRONT and a['page']>=FRONT:
                    start=next(v for v in log if v['begin']<=i+1<=v['end'])
                    assert start['begin']<=a['page']+1<=start['end']
        assert got==url and internal==local+len(links),(got-url,url-got,internal,local+len(links))
        for k,rec in enumerate(log):
            with pdf.open(files[k]) as doc:
                for j,page in enumerate(doc):
                    b=d[starts[k]+j]
                    assert page.get_text().strip() in b.get_text()
                    baseline=[(l['page']+starts[k],round(l['from'].y0,1)) for l in page.get_links()if l['kind']!=2]
                    actual=[(l['page'],round(l['from'].y0,1)) for l in b.get_links() if l['kind']==1 and l['page']>=FRONT]
                    assert baseline==actual,(k,j)
        result=dict(pages=n,bookmarks=len(toc),internal=internal,article_links=local,external=sum(got.values()),sha256=digest(final),articles=log)
        print(lang,n,'pages',internal,'internal',sum(got.values()),'URI links',len(toc),'bookmarks',flush=True)
        (P/'logs'/f'volume-{lang}.json').write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding='utf8')
if __name__=='__main__':
    for lang in sys.argv[1:] or ['zh','en']:make(lang)
