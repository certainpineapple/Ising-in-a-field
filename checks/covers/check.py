"""Independent tests using vertex deletion, with exact integer activity coefficients.
Python 3.10+, standard library only. No graph expansion or cactus enumeration used.
"""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod,comb
from functools import lru_cache
from pathlib import Path
import json

def require(ok):
    if not ok: raise ArithmeticError("failed exact comparison")

def spaces(d,k,p):
    for piv in combinations(range(d),k):
        pairs=[(i,j) for i in range(k) for j in range(piv[i]+1,d) if j not in piv]
        for v in product(range(p),repeat=len(pairs)):
            M=[[int(j==t) for j in range(d)] for t in piv]
            for (i,j),x in zip(pairs,v): M[i][j]=x
            yield tuple(tuple(row) for row in M)

def gb(d,k,p):
    return prod(p**(d-i)-1 for i in range(k))//prod(p**(k-i)-1 for i in range(k))

def lin(d,k,p,r):
    h=r-k
    return F((-1)**h*p**(h*(h+1)//2)*gb(d-k-1,h,p),p**(r*(d-k)))

def tests():
    for d in range(2,9):
        for p in [2,3,5,7]:
            for r in range(1,d):
                W=[lin(d,j,p,r) for j in range(r+1)]
                require(sum(gb(d,j,p)*abs(w) for j,w in enumerate(W))<16)
                for rank in range(d+1):
                    response=sum(gb(d-rank,j,p)*w for j,w in enumerate(W) if j<=d-rank)
                    require(response==prod((F(1,p**rank)-F(1,p**j))/(1-F(1,p**j)) for j in range(1,r+1)))

def density(mus,u,M,p,n):
    """R_x = odds at x. Removing x modifies its neighbours one at a time."""
    d=len(mus)
    @lru_cache(None)
    def nbr(v):
        a=v[:d]; sheet=v[d:]
        out=[]
        for i in range(d):
            for sign in (1,-1):
                q,k=divmod(a[i]+sign,mus[i])
                b=a[:i]+(k,)+a[i+1:]+tuple((s+q*row[i])%p for s,row in zip(sheet,M))
                out.append((b,u[i]))
        return out
    def occupancy(v,n,history,weights):
        if n==1: return [0,weights.get(v,1)]
        R=[0,weights.get(v,1)]+[0]*(n-1)
        visited=history|{v}
        varying=weights.copy()
        for w,b in nbr(v):
            if w in history: continue
            P=occupancy(w,n-1,visited,varying)
            for j in range(n,1,-1):
                R[j]+=b*sum(P[k]*R[j-k] for k in range(1,j))
            varying[w]=varying.get(w,1)*(1+b)
        # P=R/(1+R)
        P=[0]*(n+1)
        for j in range(1,n+1):
            P[j]=R[j]-sum(R[k]*P[j-k] for k in range(1,j))
        return P
    return occupancy((0,)*(d+len(M)),n,set(),{})

def verify(mus,u,p,r):
    d=len(mus); k=r+1
    sets=list(combinations(range(d),k))
    a=min(1+sum(mus[i]-1 for i in S) for S in sets)
    b=p*min(mus); n=min(a,b)
    plane=density((n+1,)*d,u,(),p,n)
    result=[F(0)]*(n+1); terms=0
    for j in range(r+1):
        w=lin(d,j,p,r)
        for M in spaces(d,j,p):
            terms+=1
            v=density(mus,u,M,p,n)
            for i,x in enumerate(v): result[i]+=w*x
    diff=[x-y for x,y in zip(result,plane)]
    expect=F(0)
    if n==a:
        for S in sets:
            if sum(mus[i]-1 for i in S)!=n-1:continue
            expect+=F((-1)**r*n**(k-1)*prod(u[i]**mus[i] for i in S),p**(r*(r+1)//2))
    if n==b: expect+=sum(u[i]**n for i in range(d) if p*mus[i]==n)
    require(not any(diff[:-1]) and diff[-1]==expect)
    ans=dict(periods=mus,u=u,prime=p,tests=r,terms=terms,degree=n,
             density_error=[str(x) for x in diff],predicted_pressure=str(expect/n))
    print(ans,flush=True)
    return ans

if __name__=='__main__':
    tests()
    out=[verify(*args) for args in [
        ((3,3),(1,1),2,1),((3,4),(2,1),2,1),((3,4),(1,2),3,1),
        ((3,3,3),(1,1,1),2,1),((3,3,3),(1,1,1),2,2),
        ((3,3,3),(1,1,1),3,2),((3,3,3),(1,2,3),3,2)]]
    Path(__file__).with_name("checks.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
