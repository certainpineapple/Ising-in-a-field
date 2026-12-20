"""Reproduce the finite examples. Python 3.10+, no network or third-party packages.
lattice.json is the exact low-order output from scripts/carpets/hypercubic/check.py
of certainpineapple/Ising-in-a-field, revision 0f07629.
Only the printed logarithmic scales and square roots use floating point.
"""
from fractions import Fraction as F
from math import comb, lcm, log, sqrt, isqrt
from heapq import heappush, heappop
from pathlib import Path
import json, hashlib

def check(ok):
    if not ok:
        raise ArithmeticError('identity failed')

def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def evaluate(a,y):
    v=0
    for x in reversed(a):
        v=v*y+x
    return v

def minimize_unit(a,den):
    """Return a rational lower and upper bound on min_[0,1] a/den.
    Convert to Bernstein form. Subdivide the interval with lowest lower
    bound. All Bernstein coefficients are stored with a common denominator.
    """
    n=len(a)-1
    b=[comb(n,k) for k in range(n+1)]
    m=lcm(*b)
    z=[sum(a[k]*(m//b[k])*comb(i,k) for k in range(i+1))
       for i in range(n+1)]
    D=m*den
    top=F(min(z[0],z[-1]),D)
    heap=[(F(min(z),D),D,z)]
    steps=0
    while top-heap[0][0]>F(1,10**14):
        steps+=1
        check(steps<2000)
        _,D,z=heappop(heap)
        L,R=[],[]
        for k in range(n+1):
            L.append(z[0]<<(n-k))
            R.append(z[-1]<<(n-k))
            z=[x+y for x,y in zip(z,z[1:])]
        D <<= n
        top=min(top,F(L[-1],D))
        for child in (L,R[::-1]):
            heappush(heap,(F(min(child),D),D,child))
    return heap[0][0],top

def beta(n):
    return F(comb(2*n,n),4**n)

def normalized(P,n,y):
    return 2*(1-y)**n*evaluate(P[n],y)/comb(2*n,n)

def single(P,n):
    ell=multiply([2*x for x in P[n]],[(-1)**j*comb(n,j) for j in range(n+1)])
    den=comb(2*n,n)**2
    a=multiply([1,-1],multiply(ell,ell))
    a[1]+=den
    check(a[0]==sum(a)==den)
    return minimize_unit(a,den)

def first_bound(P,n):
    lo,hi=F(0),F(1)
    for step in range(56):
        y=(lo+hi)/2
        X=1+sum(beta(k)*normalized(P,k,y) for k in range(1,n+1))
        if X**4 > n+1:
            lo=y
        else:
            hi=y
    K=-log(float(hi))/4
    return K*sqrt(1-1/sqrt(n+1))

def integral(P,n):
    r=n*n
    I=F(2,4**r*(r+1))*sum(F(c,comb(n+r+k+1,r+1))
                               for k,c in enumerate(P[r]))
    return 4*(r+1)*(n+1)*(n+2)*I

def report(d,N,P):
    prev=F(1)
    intervals=[]
    for i in range(1,N+1):
        l,h=single(P,i)
        check(0<l<=h<prev)
        intervals.append(dict(order=i,lower=str(l),upper=str(h)))
        prev=l
        n=isqrt(i)
        if n*n==i:
            check(4*(i+1)*beta(i)*h**(n+2)<integral(P,n))
    # Trial from a fixed mesh. It is unnecessary to solve a continuous
    # optimization problem. Only rational numbers are used in the moments.
    def test(j):
        y=F(j,1000)
        return -log(float(y))/4*sqrt(float(1-normalized(P,N,y)**2))
    y_at=max(range(1,1000),key=test)
    return dict(d=d,N=N,min_interval=[str(l),str(h)],U=float(h),
                alg_K=-log(float(h))/4,Li_K=first_bound(P,N),
                trial_y=y_at/1000,trial_K=test(y_at),
                Li_y4=float(integral(P,2))**0.25,intervals=intervals)

def main():
    base=Path(__file__).resolve().parent
    raw=(base/'lattice.json').read_bytes()
    # JSON may be transported between Windows and Unix.
    digest=hashlib.sha256(raw.decode('utf8').replace('\r\n','\n').replace('\n','\r\n').encode()).hexdigest()
    check(digest=='ffdaefb538448fb7ba3cafcf00804363250058b521b4470bad855344197c1c0e')
    rows=json.loads(raw)['rows']
    out=[]
    for d in [2,3,4,5,6,10,20]:
        P=rows[str(d)]['P']
        check(P[1]==[1]*d)
        r=report(d,len(P)-1,P)
        out.append(r)
        print('d={d:2d} N={N}  Li_K={Li_K:.9f}  U={U:.9f}  alg_K={alg_K:.9f}  y={trial_y:.3f}  trial_K={trial_K:.9f}  Li_y4={Li_y4:.9f}'.format(**r))
    (base/'bounds.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print('OK: strict descent of the algebraic bounds and comparisons at square indices.')
if __name__=='__main__':
    main()
