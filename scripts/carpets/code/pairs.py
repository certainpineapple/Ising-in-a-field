"""Exhaustive finite-graph tests for the two-point estimates (standard library)."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json

OUT=Path(__file__).resolve().parents[1]/'data'

def multiply(a,b,n):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(n+1)]

def analyze(d,edges,q,z,n):
    adj=[[] for _ in range(d)]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    mu=[len(v) for v in adj]

    def pad(v):
        return (v+[F(0)]*n)[:n+1]
    Q=[F(0)]*(d+1)
    one=[[F(0)]*(d+1) for _ in adj]
    two={(i,j):[F(0)]*(d+1) for i,j in combinations(range(d),2)}
    for s in range(1<<d):
        ids=[i for i in range(d) if s>>i&1]
        cut=sum(((s>>i)^(s>>j))&1 for i,j in edges)
        w=q**cut
        l=len(ids)
        Q[l]+=w
        for i in ids: one[i][l]+=w
        for i,j in combinations(ids,2): two[i,j][l]+=w
    den=multiply(pad(Q),pad(Q),n)
    D=[F(0)]*(n+1)
    for k in range(1,n+1):
        D[k]=(k*pad(Q)[k]-sum(D[l]*pad(Q)[k-l] for l in range(1,k)))
    a=[(comb(2*k,k)-2*sum(comb(2*k,k+l)*D[l]/d for l in range(1,k+1)))*F(1,4**k)
       for k in range(n+1)]
    ell=[a[k]*4**k/comb(2*k,k) for k in range(n+1)]
    if any(v<0 or v>u for u,v in zip(ell,ell[1:])):
        raise ArithmeticError('moment ordering')
    x=4*z/(1+z)**2
    def ev(v):return sum(t*z**i for i,t in enumerate(v))
    num=0
    for (i,j),T in two.items():
        walks=[[i]]
        while walks and not any(p[-1]==j for p in walks):
            walks=[p+[w] for p in walks for w in adj[p[-1]] if w not in p]
        if not walks:continue
        paths=[p for p in walks if p[-1]==j]
        R=len(paths[0])-1
        c=(F(1,4)*(1/q-q))**R*sum(q**(sum(mu[v] for v in p)-R) for p in paths)
        A=1-q+(R-1)*(1-q*q)/2
        # Form exact [z^k] U, then invert x=4z/(1+z)^2 triangularly.
        h=[4*(u-v) for u,v in zip(multiply(pad(T),pad(Q),n),
                                  multiply(pad(one[i]),pad(one[j]),n))]
        g=[F(0)]*(n+1)
        for k in range(1,n+1):
            h[k]-=sum(h[t]*den[k-t] for t in range(1,k))
            g[k]=(h[k]-sum(g[t]*4**t*(-1)**(k-t)*comb(k+t-1,k-t)
                           for t in range(1,k)))/4**k
        if any(g[:R+1]) or g[R+1]!=c or min(g)<0 or sum(g)>1:
            raise ArithmeticError('shortest path')
        reduced=[F(0)]*(n+1)
        for k in range(R+1,n+1):
            reduced[k]=g[k]-sum(reduced[l]*A**(k-l)/factorial(k-l)
                                for l in range(R+1,k))
        if min(reduced)<0:
            raise ArithmeticError('nonnegative remainder')
        U=4*(ev(T)*ev(Q)-ev(one[i])*ev(one[j]))/ev(Q)**2
        def exp_upper(t):
            b=F(1)
            acc=b
            for r in range(1,26):
                b*=t/r
                acc+=b
            return acc+b*t/26/(1-t/27)
        if not (c*x**(R+1)*exp_upper(A*x)<=U and
                U*exp_upper(A*(1-x))<=x**(R+1)):
            raise ArithmeticError('two-sided estimate')
        num+=1
    return num

if __name__=='__main__':

    edges=list(combinations(range(4),2))
    count=0
    for mask in range(64):
        E=[e for j,e in enumerate(edges) if mask>>j&1]
        for q in [F(1,2),F(2,3)]:
            count+=analyze(4,E,q,F(1,4),8)
    ring=analyze(8,[(i,(i+1)%8) for i in range(8)],F(1,2),F(1,4),8)
    report=dict(simple_labeled_graphs=64,connected_pair_tests=count,ring_pairs=ring,
                q=['1/2','2/3'],z='1/4',order=8)
    print(report)
    (OUT/'pairs.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
