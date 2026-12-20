"""Finite algebra checks for the four-current calculation. No critical input."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
import math
def dot(i,j):return (i&j).bit_count()&1
def q(i):return int(i==3)
def rev(i):return (i>>1)+2*(i&1)
def sign(v):return 1-2*(v&1)
O=lambda i,p:sign(q(i)+dot(i,p))
assert all(sum(O(i,p)*O(j,p) for p in range(4))==4*int(i==j) for i,j in product(range(4),repeat=2))
for a,b,u,v,c,e in product(range(2),range(2),range(4),range(4),range(2),range(2)):
    w=u^v
    s=lambda p:sign(a*q(p)+dot(u,p)+c)
    t=lambda p:sign(b*q(p)+dot(v,p)+e)
    for h,i in product(range(4),repeat=2):
        y=sum(O(i,p)*s(p)*t(p^h) for p in range(4))
        exponent=dot(v^(b*w),h)+c+e+q(w)
        if a==b:assert y==4*int(i==(w^(b*rev(h))))*sign(exponent)
        else:assert y==2*sign(exponent+dot(rev(w),i)+b*dot(i,h))
C=Counter()
for col in product(range(4),repeat=4):
    if any(q0%2 for q0 in Counter(col).values()):continue
    C[tuple(j for j in range(4) if col[j]==col[0])]+=math.prod(O(i,p) for i,p in enumerate(col))
assert C=={(0,1,2,3):-4,(0,1):4,(0,2):4,(0,3):4}
print("4096 transform entries and four color sums verified")
def graph(n,edges):
    weights=[]
    for sig in product((-1,1),repeat=n):
        w=math.prod(k if sig[i]==sig[j] else 1 for i,j,k in edges)
        weights.append((sig,w))
    z=sum(w for s,w in weights)
    mean=lambda f:F(sum(w*f(s) for s,w in weights),z)
    X=mean(lambda s:sum(s)**2);D=3*X*X-mean(lambda s:sum(s)**4)
    B=sum(mean(lambda s:s[i]*s[j])**2 for i,j in product(range(n),repeat=2))
    assert X**4<=12*n*n*D*B
for mask in range(1<<10):
    graph(5,[(i,j,2+(i+2*j)%4) for l,(i,j) in enumerate(combinations(range(5),2)) if mask>>l&1])
print("1024 five-site graphs, including disconnected graphs and the edgeless case")
