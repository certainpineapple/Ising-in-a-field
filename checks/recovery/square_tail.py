"""Cumulative critical two-point coefficients on the square lattice.
All identity tests are carried out in Q(sqrt(2)). No Monte Carlo sampling.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
from sympy import QQ, sqrt
from math import comb
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def unpack_signed(value, exponent):
    """Decode P(2**exponent) when all coefficients have modulus < base/2."""
    base=1<<exponent
    poly=[]
    while value:
        digit=value % base
        if digit>=base//2: digit-=base
        assert abs(digit)<base//2
        poly.append(digit)
        value=(value-digit)//base
    return tuple(poly or [0])


def evaluate(row, v):
    result=0
    for a in reversed(row):
        result=result*v+a
    return result


def occupation(graph, q, N, seed=(0,), value=None, choose_last=False):
    """c_k(seed) for k=0,...,N. 'value=None' gives the entire V polynomial.

    The l1 norm of each row at order k is <= 2**((q+1)*k) by induction.
    A single integer evaluation therefore encodes even signed coefficients.
    For a numerical evaluation use an int or Fraction for value.
    """
    if q < 1 or N < 0:
        raise ValueError('expected q>=1, N>=0')
    bits=(q+1)*N+2
    V=1<<bits if value is None else value
    powers=[V**j for j in range(q+1)]
    factors=[(1+V)**j for j in range(q+1)]
    seed=frozenset(seed)

    def row(A,k):
        if not A: return int(k==0)
        if len(A)>k: return 0
        if len(A)==k:
            # The k specified sites are then the only occupied sites.
            for i in A:
                if len(graph[i])!=q: raise ValueError('incomplete ball at seed')
            pairs=sum(j in A and i<j for i in A for j in graph[i])
            return (1+V)**pairs
        return inner(A,k)

    @lru_cache(maxsize=200000)
    def inner(A,k):
        i=max(A) if choose_last else min(A)
        if len(graph[i])!=q:
            raise ValueError('ball too small for this seed and order')
        rest=A-{i}
        free=[j for j in graph[i] if j not in rest]
        h=q-len(free)
        out=0
        for size in range(min(k-len(A),len(free))+1):
            for extra in combinations(free,size):
                B=rest.union(extra)
                out+=powers[size]*(row(B,k-1)-row(B|{i},k-1))
        return factors[h]*out

    ans=[row(seed,k) for k in range(N+1)]
    inner.cache_clear()
    if value is not None: return ans
    return [unpack_signed(a,bits) for a in ans]


def to_s(V_polynomial,q,k):
    """Convert s^(q*k) c_k(S;s^(-2)-1) to nonnegative powers of s."""
    out=[0]*(q*k+1)
    for j,c in enumerate(V_polynomial):
        if not c: continue
        assert q*k>=2*j
        for i in range(j+1):
            out[q*k-2*i]+=c*comb(j,i)*(-1)**(j-i)
    return tuple(out)


def pressure_rows(graph,q,N):
    """Return c_k({o}) in V, D_k in s, and 4^k*a_k in s. D_0=0."""
    c=occupation(graph,q,N)
    D=[to_s(row,q,k) for k,row in enumerate(c)]
    a=[]
    for n in range(N+1):
        row=[comb(2*n,n)]+[0]*(q*n)
        for j in range(1,n+1):
            factor=-2*comb(2*n,n+j)
            for e,val in enumerate(D[j]):
                row[e]+=factor*val
        a.append(tuple(row))
    return c,D,a


def via_deletion(graph,q,N,removed=()):
    """Independent integer polynomial check via successive site deletions.
    After conditioning the current spin, neighbouring weights change one by
    one. No subset recurrence or leading-set formula is used here.
    """
    bits=(q+1)*N+2
    V=1<<bits
    active=set(removed)
    if 0 in active: raise ValueError('cannot remove the observed root')
    strength=[1]*len(graph)
    def occ(i,k):
        if k==1: return [0,strength[i]]
        active.add(i)
        touched=[]
        ratio=[strength[i]]+[0]*(k-1)
        for j in graph[i]:
            if j in active: continue
            f=occ(j,k-1)
            for a in range(k-1,0,-1):
                ratio[a]+=V*sum(f[b]*ratio[a-b] for b in range(1,a+1))
            strength[j]*=1+V
            touched.append(j)
        for j in touched: strength[j]//=(1+V)
        active.remove(i)
        val=[0]
        for a in range(k):
            val.append(ratio[a]-sum(val[b]*ratio[a-b] for b in range(1,a+1)))
        return val
    if N==0: return [(0,)]
    return [unpack_signed(x,bits) for x in occ(0,N)]

N=10
K=QQ.algebraic_field(sqrt(2))
s=K.from_sympy(sqrt(2)-1)
e=(0,1)
o=(0,0)
rings=Counter(tuple(sorted(map(abs,r))) for r in product(range(-N,N+1), repeat=2)
              if sum(map(abs,r))<N)
points=[o]+[r for r in product(range(-N,N+1),repeat=2) if 0<sum(map(abs,r))<=N]
idx={r:i for i,r in enumerate(points)}
graph={i:[idx[v] for v in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if v in idx]
       for (x,y),i in idx.items()}

def val(x):
    return float(K.to_sympy(x).evalf(26))

def sign(x):
    # Sign of a+b*sqrt(2) by exact rational comparison.
    t=x.to_list()
    if not t: return 0
    a=t[-1]
    b=t[-2] if len(t)>1 else 0
    if not b: return 1 if a>0 else -1
    if b<0: return -sign(-x)
    return 1 if a>=0 or 2*b*b>a*a else -1

def occ(removed=()):
    c=via_deletion(graph,4,N,removed)
    return [evaluate(to_s(row,4,j),s) for j,row in enumerate(c)]

def main():
    D=occ()
    a=[(K(comb(2*n,n))-2*sum((comb(2*n,n+j)*D[j] for j in range(1,n+1)), K.zero))/K(4**n)
       for n in range(N+1)]
    H=[sum(a[i]*a[n-i] for i in range(n+1)) for n in range(N+1)]
    g={o:[K.zero]+[H[n-1]-H[n] for n in range(1,N+1)]}
    for r in sorted(rings):
        if r==o: continue
        cut=occ((idx[r],))
        diff=[D[j]-cut[j] for j in range(N+1)]
        U=[4*(diff[j]-sum((D[l]*diff[j-l] for l in range(1,j+1)),K.zero)) for j in range(N+1)]
        g[r]=[K.zero]+[sum(K(j*comb(2*n,n-j))*U[j] for j in range(1,n+1))/K(n*4**n)
                        for n in range(1,N+1)]
        d=sum(r)
        assert all(not v for v in g[r][:d+1])
        # sinh(2Kc) = 1.
        assert g[r][d+1]==K(comb(d,r[0]))*s**(3*d+4)/K(2**d)
        assert all(sign(v)>=0 and sign(b-v)>=0 for b,v in zip(g[o],g[r]))
    print('orbits',len(rings),'sites',sum(rings.values()),flush=True)
    rows=[]
    S={r:K.zero for r in rings}
    for n in range(1,N+1):
        for r in rings: S[r]+=g[r][n]
        W=sum(S[r]*t for r,t in rings.items())
        assert W==sum(a[:n])-2*n*a[n]
        assert S[o]+H[n]==K.one
        # At criticality the zero-field nearest-neighbour value is 1/sqrt(2).
        exact=(K.one+s)/K(2)
        assert sign(exact-S[e])>=0 and sign(S[e]+H[n]-exact)>=0
        rows.append({'n':n,'W':val(W),'H':val(H[n]),'S(e)':val(S[e]),'W_by_distance':[
            val(sum(S[r]*t for r,t in rings.items() if sum(r)==d)) for d in range(N)]})
    out={'order':N,'orbits':len(rings),'sites':sum(rings.values()),'rows':rows,
         'g_exact':{str(r):[str(K.to_sympy(v)) for v in g[r]] for r in sorted(rings)}}
    Path(__file__).with_name('square-tail-checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(rows[-1])

if __name__=='__main__': main()
