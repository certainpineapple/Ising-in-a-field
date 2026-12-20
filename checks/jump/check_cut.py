"""Independent checks of the two-copy cut. Python 3. No theorem uses these counts."""
from itertools import product
from math import prod
from fractions import Fraction
import json

def frame(seq):
    pts=[(0,0)]
    a=1
    q=0
    for b in seq:
        pts=[(x+a*i,y+a*j) for i in range(b) for j in range(b)
             if min(i,j,b-1-i,b-1-j)==0 for x,y in pts]
        q+=a*(b//2)
        a*=b
    return pts,a,q

def strip(seq,n):
    pts,a,q=frame(seq)
    return {(x+k*a-q,y) for k in range(-n,n+1) for x,y in pts if -n*a<=x+k*a-q<n*a}

def geometry():
    count=0
    for prior in [(),(3,),(4,),(5,),(3,3),(3,4),(4,3)]:
        a=prod(prior)
        for b in [3,4,5,6,7,8,9,13,16,17,24,31,32,65]:
            T=max(1,b//8)
            small=strip(prior,T)
            wide=strip((*prior,b),1)
            bottom=small
            top={(x,y+(b-1)*a) for x,y in small}
            assert not bottom.intersection(top)
            assert bottom.union(top).issubset(wide)
            for group in [bottom,top,wide]:
                assert len(group)==2*sum(x<0 for x,y in group)
            count+=1
    return count

def part(points):
    # b_1=3.  Each factor is 1+sigma_i*sigma_j/(1+F(d)^2).
    # Use 2^-n times the partition sum.  This adds a separable constant
    # per edge to the Ising energy.  For comparing increments with missing
    # edges, one has to restore the cosh factors via a square, see below.
    points=sorted(points)
    n=len(points)
    edges=[]
    for i,(x,y) in enumerate(points):
        for j in range(i):
            z,t=points[j]
            d=max(abs(x-z),abs(y-t))
            F=Fraction(d) if d<3 else Fraction(8*d,3)
            m=1+F**2
            A,B=m.numerator,m.denominator
            edges.append((i,j,A+B,A-B))
    # unnormalised edge factor A+B or A-B is proportional to
    # exp(atanh(B/A) sigma_i sigma_j). The common factor is sqrt(A^2-B^2).
    total=0
    for mask in range(1<<(n-1)):
        total+=prod(lo if ((mask>>i)^(mask>>j))&1 else hi for i,j,hi,lo in edges)
    return Fraction((2*total)**2,prod(hi*lo for i,j,hi,lo in edges)*4**n)

def ratio(seq,n):
    region=strip(seq,n)
    half={(x,y) for x,y in region if x<0}
    return part(region)/part(half)**2

if __name__=="__main__":
    p=[ratio((),n) for n in (1,2,3)]
    assert 1<=p[0]<=p[1]<=p[2]
    h=ratio((3,),1)
    assert h>=p[0]**2
    print(json.dumps(dict(embeddings=geometry(),exp_2P1=list(map(float,p)),exp_2P2=float(h),
                          exp_4P1_lower=float(p[0]**2),exact_comparison=True),indent=2))
