"""Certified signs of the periodic carpet Ising critical polynomial.
Only integers and fractions are used in the sign decisions. Python 3.10+.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import json

OUT = Path(__file__).resolve().parents[1]/'data'

def graph(m):
    n = 3**m
    pts = [(0,0)]
    for _ in range(m):
        pts = [(3*x+i,3*y+j) for x,y in pts for i in range(3) for j in range(3)
               if (i,j)!=(1,1)]
    ports = {p: {} for p in pts}
    edges = []
    for x,y in sorted(pts):
        for d,(u,v) in enumerate(((x+1,y),(x,y+1))):
            b = u%n,v%n
            if b in ports:
                e = len(edges)
                ports[x,y][d] = 2*e
                ports[b][d+2] = 2*e+1
                edges.append(((x,y),b,int(u==n)+2*int(v==n)))
    return ports,edges

def nested(edges,m):
    # Delay edges crossing the central cuts of progressively larger tiles.
    def cut_index(e):
        (x,y), (u,v), _=edges[e]
        r=0
        w=(2*(x if y==v else y)+1)
        while r<m and w%3==0:
            r+=1
            w//=3
        side=3**(r+1)
        return (r,(x+side//2)%3**m//side,(y+side//2)%3**m//side, y==v, x,y)
    return sorted(range(len(edges)),key=cut_index)

def certify(m,t,bits=144):
    ports,edges=graph(m)
    S=1<<bits
    rows=[{} for _ in range(2*len(edges))]
    def put(i,j,c,r):
        rows[i][j]=(c,r)
        rows[j][i]=(-c,r)
    # Bounds are immutable and shared by the initial sparse entries.
    unit=(S,0)
    minus=(-S,0)
    for e in range(len(edges)):
        rows[2*e][2*e+1]=unit
        rows[2*e+1][2*e]=minus
    mid,rem=divmod(t.numerator*S,t.denominator)
    negt=(-mid,int(bool(rem)))
    post=(mid,int(bool(rem)))
    for w in ports.values():
        for a,b in combinations(sorted(w),2):
            rows[w[a]][w[b]]=negt
            rows[w[b]][w[a]]=post
    nsites=len(ports)
    del ports
    sign=1
    neg=[]
    mind=S
    maxwidth=0
    steps=0
    Z=(0,0)
    for count,e in enumerate(nested(edges,m),1):
        a,b=2*e,2*e+1
        A,B=rows[a],rows[b]
        p,r=A.pop(b)
        B.pop(a)
        margin=abs(p)-r
        if margin<=0:
            raise ArithmeticError(("uncertain pivot, increase --bits",m,t,bits,count))
        mind=min(mind,margin)
        if p<0:
            sign=-sign
            neg.append(count)
        adj=[]
        for i in sorted(A.keys()|B.keys()):
            ai,ra=A.get(i,Z)
            bi,rb=B.get(i,Z)
            adj.append((i,ai,ra,bi,rb))
            rows[i].pop(a,None)
            rows[i].pop(b,None)
        maxwidth=max(maxwidth,len(adj))
        for (i,x,rx,y,ry),(j,z,rz,w,rw) in combinations(adj,2):
            # New entry = old + (y*z - x*w)/p. Radii round outward.
            u=y*z-x*w
            U=(abs(y)*rz+abs(z)*ry+ry*rz+
               abs(x)*rw+abs(w)*rx+rx*rw)
            if not u and not U:
                continue
            v=u//p
            R=(U+abs(v)*r+abs(u-v*p)+margin-1)//margin
            c,rc=rows[i].get(j,Z)
            put(i,j,c+v,rc+R)
            steps+=1
        rows[a]=rows[b]=None
    if count!=len(edges) or any(row is not None for row in rows):
        raise ArithmeticError("incomplete elimination")
    return dict(level=m,t=str(t),vertices=nsites,edges=len(edges),bits=bits,
                sign=sign,negative_pivots=neg,front=maxwidth,updates=steps,
                min_abs_pivot_times_scale=mind)

def direct_one(t):
    # Separately enumerate all even subgraphs of the 8-site torus.
    ports,edges=graph(1)
    idx={v:i for i,v in enumerate(ports)}
    out=F(0)
    for mask in range(1<<len(edges)):
        odd=wind=0
        for k,(a,b,z) in enumerate(edges):
            if (mask>>k)&1:
                odd^=(1<<idx[a])^(1<<idx[b])
                wind^=z
        if not odd:
            out+=(-1 if wind else 1)*t**mask.bit_count()
    return int(out>0)-int(out<0)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--m',type=int)
    p.add_argument('--t',type=F)
    p.add_argument('--bits',type=int,default=144)
    p.add_argument('--max-level',type=int,default=6)
    args=p.parse_args()
    if args.m is not None:
        if not args.t or not 0<args.t<1 or args.m<1:
            p.error('use --m with --t in (0,1)')
        print(certify(args.m,args.t,args.bits),flush=True)
        return
    out=[]
    for m,pair in [(1,('2/5','7/10')),(2,('54034/100000','54035/100000')),
                   (3,('56348/100000','56349/100000')),
                   (4,('57533/100000','57534/100000')),
                   (5,('581475/1000000',)),(6,('58475/100000',))]:
        if m>args.max_level:
            break
        for expected,q in zip([1,-1],pair):
            t=F(q)
            res=certify(m,t,max(args.bits,256 if m>=6 else 0))
            print(res,flush=True)
            if res['sign']!=expected or (m==1 and direct_one(t)!=expected):
                raise ArithmeticError("sign test")
            out.append(res)
    OUT.mkdir(exist_ok=True)
    (OUT/('periodic.json' if args.max_level>=6 else 'periodic_partial.json')).write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')

if __name__=='__main__':
    main()
