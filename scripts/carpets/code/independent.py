"""Separate finite checks for both certificates. No Pfaffians in the spin sum."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from collections import Counter
import json
from dual import dual,automaton

OUT=Path(__file__).resolve().parents[1]/'data'

def occupied(x,y):
    while x or y:
        if x%3==y%3==1:
            return False
        x//=3
        y//=3
    return True

def spin_sign(m,t):
    # On rows of periodic C_m use two choices of spin twist on each seam.
    # Summing over a spin absent from the next row pays no vertical weight.
    n=3**m
    X=t.numerator
    Y=t.denominator
    rows=[tuple(x for x in range(n) if occupied(x,y)) for y in range(n)]
    j=min(range(n),key=lambda y:len(rows[y]))
    rows=rows[j:]+rows[:j]
    def z(hor,ver):
        def east(row):
            w={}
            for spins in product([-1,1],repeat=len(row)):
                d=dict(zip(row,spins))
                v=1
                for x in row:
                    if (x+1)%n in d:
                        v*=Y+X*d[x]*d[(x+1)%n]*(hor if x==n-1 else 1)
                w[spins]=v
            return w
        weights=list(map(east,rows))
        total=0
        for first,w in weights[0].items():
            a={first:w}
            for i in range(1,n):
                pre=rows[i-1]
                nxt=rows[i]
                common=sorted(set(pre)&set(nxt))
                l=[pre.index(v) for v in common]
                r=[nxt.index(v) for v in common]
                v=Counter()
                for s,value in a.items():
                    v[tuple(s[c] for c in l)]+=value
                for k in range(len(common)):
                    tmp=Counter()
                    for s,value in v.items():
                        opp=s[:k]+(-s[k],)+s[k+1:]
                        tmp[s]+=(Y+X)*value
                        tmp[opp]+=(Y-X)*value
                    v=tmp
                a={s:w*v[tuple(s[c] for c in r)] for s,w in weights[i].items()}
            for last,w in a.items():
                for x in set(rows[0])&set(rows[-1]):
                    w*=Y+ver*X*first[rows[0].index(x)]*last[rows[-1].index(x)]
                total+=w
        return total
    raw=-z(1,1)+z(1,-1)+z(-1,1)+z(-1,-1)
    return int(raw>0)-int(raw<0)

def dual_short(k,limit):
    # Explicitly unroll nearby copies in the plane and check that the
    # automaton contains all simple paths over this bounded length.
    n=3**k
    nb,rank,lines,raw=dual(k)
    starts,rows,ends,tilt=automaton(k)
    seq=[(u,v) for u in sorted(lines) for v in nb[u]]
    seq+=[(u,v) for u in nb if u not in lines for v in nb[u]]
    def move(u,v,i,j):
        dx,dy,z=raw[u,v]
        if dx==1 and z==n-1: i+=1
        if dy==1 and z==n-1: j+=1
        if dx==-1 and z==n-1: i-=1
        if dy==-1 and z==n-1: j-=1
        return (v,i,j)
    counts=[0]*(limit+1)
    # The state indices of the first edges are assigned in the order seq.
    def step(state,u,v,seen,r,weight):
        counts[r]+=weight
        if r==limit:
            return
        a,b,c=v
        nextrow=rows[state]
        for j,m in nb[a].items():
            nxt=move(a,j,b,c)
            if nxt in seen: continue
            # Compare the unrolled path against the exported transition row.
            possibilities=[(t,l) for t,l in nextrow if arcs[t]==(a,j)]
            if len(possibilities)!=1 or possibilities[0][1]!=m:
                raise ArithmeticError(('missing path',seen,nxt))
            seen.add(nxt)
            step(possibilities[0][0],v,nxt,seen,r+1,weight*m)
            seen.remove(nxt)
    # Extract just the oriented edge of each numbered state for this check.
    _,_,_,_,arcs=automaton(k,export_arcs=True)
    if seq!=arcs[:len(seq)]: raise ArithmeticError('state ordering')
    for state,(u,v) in enumerate(seq):
        dest=move(u,v,0,0)
        step(state,(u,0,0),dest,{(u,0,0),dest},1,nb[u][v])
    return counts

if __name__=='__main__':
    results={}
    for m,params in [(1,['2/5','7/10']),(2,['54034/100000','54035/100000'])]:
        vals=[spin_sign(m,F(s)) for s in params]
        if vals!=[1,-1]:
            raise ArithmeticError('spin sum mismatch')
        results['twists_'+str(m)]=dict(parameters=params,signs=vals)
    results['lifted_k2_paths']=dual_short(2,7)
    print(results)
    (OUT/'independent.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
