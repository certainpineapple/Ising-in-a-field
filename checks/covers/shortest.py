"""Compare the minimum displacement count against the density recursion on individual covers."""
from check import density, prod, F, require
from itertools import product
from math import factorial
def test(m,u,forms,p):
    d=len(m)
    moves=[]
    for z in product(range(-p,p+1),repeat=d):
        if any(z) and all(sum(x*y for x,y in zip(row,z))%p==0 for row in forms):
            moves.append(tuple(abs(t)*r for t,r in zip(z,m)))
    D=min(map(sum,moves))
    # p e_i belongs to the kernel, hence the search box contains all minimizing words.
    v=sum(factorial(D)//prod(factorial(n) for n in x)*prod(t**n for t,n in zip(u,x)) for x in moves if sum(x)==D)
    a=density(m,u,forms,p,D); b=density((D+1,)*d,u,(),p,D)
    require(a[:D]==b[:D] and 2*(a[D]-b[D])==v)
    print(m,u,forms,p,'D =',D,'coefficient =',F(v,2*D))
for m in [(3,3),(3,4)]:
    for p,t in [(2,0),(2,1),(3,1),(3,2),(5,2)]:
        test(m,(2,3),((1,t),),p)
test((3,3,3),(1,2,3),((1,1,1),),3)
test((3,4,3),(2,3,2),((1,1,0),(0,1,1)),2)
