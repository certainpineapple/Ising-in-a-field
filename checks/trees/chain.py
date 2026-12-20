"""Verify the zero fourth cumulant and three-point decay by direct path sums."""
from itertools import product
from fractions import Fraction as F
from math import prod
def run(M,r,marked):
    # Any such stationary positive two-state reversible chain with r>0 has positive Ising coupling.
    v=1-M*M
    pi=lambda a:(1+a*M)/2
    T=lambda a,b:r*(a==b)+(1-r)*pi(b)
    assert T(1,1)*T(-1,-1)>T(1,-1)*T(-1,1)>0
    length=marked[-1]+1
    states=[(s,pi(s[0])*prod(T(a,b) for a,b in zip(s,s[1:]))) for s in product((-1,1),repeat=length)]
    def avg(*positions):return sum(w*prod(s[i]-M for i in positions) for s,w in states)
    x,y,z,t=marked
    assert avg()==1 and avg(x)==0 and avg(x,y)==v*r**(y-x)
    assert avg(x,y,z)==-2*M*v*r**(z-x)
    u=avg(x,y,z,t)-avg(x,y)*avg(z,t)-avg(x,z)*avg(y,t)-avg(x,t)*avg(y,z)
    assert u==v*r**(t-x)*(4*M*M-2*v*r**(z-y))
    return u
for M,r in [(F(1,3),F(1,4)), (F(1,4),F(1,3)), (F(3,7),F(2,5))]:
    for i,j in product((1,2,3),repeat=2):
        y=run(M,r,(0,i,i+1,i+j+1))
        if M==F(1,3):assert y==0
print("27 centered sums, including 9 strictly ferromagnetic examples with U4=0")
