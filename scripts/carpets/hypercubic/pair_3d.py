"""Two marked-site expansion and rigorous spatial bounds for y=2/5 on Z^3.
Run next to check.py, pressure_interval.py and results.json. Python >=3.10.
Fixed distances and degrees. Only the standard library is used.
"""
from functools import cache
from math import comb, isqrt
from fractions import Fraction as F
from pathlib import Path
import json
from pressure_interval import bounds, log_bounds, display

N=7
y=F(2,5)
origin=(0,0,0)
@cache
def near(t):
    return frozenset(tuple(u+(sign if i==j else 0) for j,u in enumerate(t))
                     for i in range(3) for sign in [-1,1])

def dist(u,v):
    return sum(abs(a-b) for a,b in zip(u,v))

def mul(p,q):
    return [sum(p[i]*q[k-i] for i in range(k+1)) for k in range(N+1)]

@cache
def total(adj):
    # adj gives the indices of earlier neighbours in an induced graph.
    # Vertex 0 and vertex 1 are marked. All other sites are frozen plus.
    # Coefficients are in s, where z = 125 s, hence all integers.
    Q,A,B,C=([0]*(N+1) for j in range(4))
    edges=[0]*(1<<len(adj))
    for mask in range(len(edges)):
        j=mask.bit_length()-1
        if j>=0:
            t=mask^(1<<j)
            edges[mask]=edges[t]+(adj[j]&t).bit_count()
        k=mask.bit_count()
        e=edges[mask]
        w=2**(3*k-e)*5**e
        Q[k]+=w
        if mask&1:A[k]+=w
        if mask&2:B[k]+=w
        if mask&3==3:C[k]+=w
    num=[4*(a-b) for a,b in zip(mul(C,Q),mul(A,B))]
    den=mul(Q,Q)
    for k in range(1,N+1):
        num[k]-=sum(den[j]*num[k-j] for j in range(1,k+1))
    return tuple(num)

def pair(r):
    # Every connected support containing both marks has a growth order
    # starting from the origin. Prune only if too few vertices remain.
    family={frozenset((origin,))}
    known={}
    d=dist(r,origin)
    out=[0]*(N+1)
    for n in range(1,N+1):
        nxt=set()
        for S in family:
            if r in S:
                order=[origin,r]+sorted(S-{origin,r})
                adj=tuple(sum(1<<i for i in range(j) if order[i] in near(v))
                          for j,v in enumerate(order))
                coeff=list(total(adj))
                for mask in range((1<<(n-2))-1):
                    T=frozenset([origin,r]+[order[i+2] for i in range(n-2) if mask>>i&1])
                    if T in known:
                        c=known[T]
                        for j in range(len(T),N+1):coeff[j]-=c[j]
                assert all(c==0 for c in coeff[:n])
                if n<N:known[S]=coeff
                for j in range(n,N+1):out[j]+=coeff[j]
            if n<N:
                for a in frozenset.union(*(near(b) for b in S))-S:
                    if r not in S and dist(a,r)>N-n-1 and min(dist(v,r) for v in S)>N-n-1:
                        continue
                    nxt.add(S|{a})
        family=nxt
    # z = (x/4)(1+z)^2. Lagrange inversion.
    g=[F(0)]+[sum(F(out[j]*j*comb(2*k,k-j),125**j*k*4**k) for j in range(1,k+1))
              for k in range(1,N+1)]
    assert all(t>=0 for t in g) and sum(g)<=1
    assert not any(g[:d+1])
    paths=comb(d,r[0])*comb(d-r[0],r[1])
    assert g[d+1]==paths*y**3*(y**2*(1-y)/4)**d
    return g

def axis(rows):
    # c = y^3*(1/sqrt(y)-1). A rational lower bound suffices for both ends.
    Q=10**22
    c=y**3*(F(isqrt(Q*Q*y.denominator//y.numerator),Q)-1)
    z=F(1,4)
    x=4*z/(1+z)**2
    p0=bounds(rows,3,N,y,F(1))['intersection']
    ph=bounds(rows,3,N,y,z)['intersection']
    a=2*(ph[0]-p0[1])+2*c*(1-x)
    b=2*ph[1]+F(3,2)*log_bounds(y)[1]-log_bounds(y**2*(1-y))[0]-2*c*x
    assert 0<a<=b
    print("y=2/5, h=log(2), N=7")
    print("axis inverse length",display((a,b)))
    print("axis correlation length",display((1/b,1/a)))

if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('results.json').read_text('utf8'))['rows']['3']
    axis(rows)
    # One fixed y test in the K_c bound of the critical-field diagnostic.
    t=F(12,25)
    ell=2*(1-t)**N*sum(v*t**k for k,v in enumerate(rows['P'][N]))/comb(2*N,N)
    base=10**22
    a=1-ell*ell
    kl=log_bounds(1/t)[0]/4*F(isqrt(base*base*a.numerator//a.denominator),base)
    assert kl>F(1326112,10**7) and 1/kl<F(754085,100000)
    print("N=7 using y=12/25 in K_c test: K_c>0.1326112, k_B T_c/J<7.54085")
    print("y=2/5, h=log(10), N=7")
    z=F(1,100)
    x=4*z/(1+z)**2
    for v in [(1,0,0),(2,0,0),(1,1,0)]:
        g=pair(v)
        if v==(1,0,0):
            # Check each coefficient against the K derivative of the pressure.
            a=[F(1)]
            for n in range(1,N+1):
                row=rows['P'][n]
                p=sum(t*y**k for k,t in enumerate(row))
                dp=sum(k*t*y**(k-1) for k,t in enumerate(row) if k)
                an=F(2,4**n)*(1-y)**n*p
                a.append(an)
                deriv=F(2,4**n)*((1-y)**n*dp-n*(1-y)**(n-1)*p)
                m2=sum(a[k]*a[n-k] for k in range(n+1))-sum(a[k]*a[n-1-k] for k in range(n))
                assert g[n]==2*y*deriv/(3*n)-m2
        lo=sum(t*x**j for j,t in enumerate(g))
        print(v,"coefficients",*[str(t) for t in g])
        print(v,display((lo,lo+(1-sum(g))*x**(N+1)),digits=15))
