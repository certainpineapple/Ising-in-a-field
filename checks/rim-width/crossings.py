"""Finite sanity checks of conventions and inequalities in B27. These are not proofs."""
from itertools import product
from math import exp,log,log1p,sqrt,tanh
from pathlib import Path
from collections import defaultdict
from fractions import Fraction
import json

def edges(L,h):
    p=[]; d=[]
    for x in range(L):
        for y in range(h):
            if x+1<L:
                p.append(((x,y),(x+1,y)))
                d.append(((x,y-1),(x,y)))
            if y+1<h:
                p.append(((x,y),(x,y+1)))
                d.append(((x-1,y),(x,y)))
    return p,d

def components(e,mask,wire,join):
    verts=set(a for edge in e for a in edge)
    root={v:v for v in verts}
    def find(v):
        while root[v]!=v:
            v=root[v]
        return v
    def unite(u,v):
        root[find(u)]=find(v)
    for i,(u,v) in enumerate(e):
        if mask & (1<<i):
            unite(u,v)
    actual=bool(set(map(find,join[0])) & set(map(find,join[1])))
    for v in wire[1:]:unite(wire[0],v)
    return len(set(map(find,verts))),actual

def duality(L,h):
    p,d=edges(L,h)
    pb=[(x,y) for x in range(L) for y in range(h) if x in [0,L-1] or y in [0,h-1]]
    db=[v for e in d for v in e if v[0] in [-1,L-1] or v[1] in [-1,h-1]]
    horizontal=[[(x,y) for y in range(h)] for x in [0,L-1]]
    vertical=[[(x,y) for x in range(L-1)] for y in [-1,h-1]]
    result=[]
    for iswired in [True,False]:
        ratios=set()
        for mask in range(2**len(p)):
            nc,x=components(p,mask,pb if iswired else [],horizontal)
            nd,y=components(d,2**len(p)-1-mask,[] if iswired else db,vertical)
            assert x!=y
            # FK q=2 odds 3 and 2/3, dual products 2.
            v=mask.bit_count()
            ratios.add(Fraction(3**v*2**nc,2**nd)/Fraction(2,3)**(len(p)-v))
        assert len(ratios)==1
        result.append(str(ratios.pop()))
    return result

def occupy(b,w,x,y):
    for i in range(len(b)):
        u,v=x%b[i],y%b[i]
        if min(u,v,b[i]-1-u,b[i]-1-v)<w:
            x//=b[i];y//=b[i]
        else:return False
    return True

def cuts(b):
    L=1;a=0
    for base in b:
        a+=L;L*=base
    k=sum(occupy(b,1,a,y) and occupy(b,1,a+1,y) for y in range(L))
    assert k==2**len(b)
    return k

def strips(b,w,ell):
    H=2*w;m=H-1
    def keep(x,y):
        return min(x%b,y%b,b-1-x%b,b-1-y%b)<w
    vert=[set(range(s*b-w,s*b+w)) for s in range(1,ell)]
    hori=[set(range(s*b-w,s*b+w)) for s in range(1,H)]
    assert len(set().union(*vert))==H*(ell-1)
    assert len(set().union(*hori))==H*m
    for group in [vert,hori]:
        for seam in group:
            assert all(keep(x,y) for x in seam for y in range(b))
    for s in range(ell):
        for t in range(s+1,min(ell,s+m)+1):
            assert min(ell*b,t*b+w)-max(0,s*b-w)<=H*b
    for k in range(1,7):
        for l in range(b+H+1,k*b+1):
            n=(l+b-1)//b
            assert n<=k and l//n>=w and (l+n-1)//n<=b
    return len(vert),len(hori)

def recurrence():
    count=0
    for h in [4,6,8,10,32,64,128,1024]:
        m=h-1; w=h//2
        D=log(4*h)+m*log(2*h)
        assert D/(m-1)<=log(33*h)
        assert 3*h/(m-1)<=6
        for logQ in [(2*m+6)*log(2),m*5,m**2*2,m**4*2]:
            assert logQ/2 >= (w+1)*log(2)
            assert logQ-(m+2)*log(2)>=log(16)
            for n in range(1,20):
                def T(i):return sum(Fraction(1,m**k) for k in range(i))
                logQ=Fraction(logQ)
                d0=T(n)*(logQ-2)-10
                i=0
                while d0>logQ:
                    assert i<n-1
                    assert logQ-d0>=-logQ/(m-1)
                    d0=m*(d0-logQ+2)
                    i+=1
                count+=1
    return count

def limit(a):
    u=exp(1/(2*a))
    K=.5*log(.5*(1+u+sqrt((1+u)**2+4*u)))
    assert abs(2*K+log(tanh(K))-1/(2*a))<1e-10
    return 1/K

results={
    'fk_exact_ratios_wired_free':{str((x,y)):duality(x,y) for x,y in [(2,2),(2,3),(3,2),(3,3)]},
    'mixed_radix_cuts':{str(b):cuts(b) for b in [(4,),(4,5),(4,7,9),(8,9,10,11)]},
    'wall_supports':{str((b,w,l)):strips(b,w,l) for b in range(5,17) for w in range(2,(b+1)//2) for l in [1,2,b,b+2*w]},
    'recurrence_cases':recurrence(),
    'reduced_temperatures':{str(a):limit(a) for a in [0.25,1.,float('inf')]}}
Path(__file__).with_name('finite-checks.json').write_text(json.dumps(results,indent=1),encoding='utf8')
print({k:len(v) if k=='wall_supports' else v for k,v in results.items()})
