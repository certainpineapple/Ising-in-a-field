"""No deletion recursion: compute all covariances from configurations and verify the tail bound."""
from fractions import Fraction as F
from itertools import combinations,product,permutations
from collections import Counter
from math import prod,factorial
def run(n,E,constant=False):
    z=[F(2,5) if constant or i==0 else F(1+i%2,6) for i in range(n)]
    qi=[F(1,3) if constant else F(1+j%3,4) for j in range(len(E))]
    x=max(z);q=min(qi,default=F(1))
    deg=[sum(i in e for e in E) for i in range(n)]
    def t(m):return (1-q**(2*m))/(1-x*x*q**(2*m))
    Z=F(0);m=[F(0)]*n;pair=[[F(0)]*n for _ in range(n)]
    for S in product((1,-1),repeat=n):
        w=prod(a for a,v in zip(z,S) if v<0)*prod(b for (i,j),b in zip(E,qi) if S[i]!=S[j])
        Z+=w
        for i,s in enumerate(S):
            m[i]+=w*s
            for j,r in enumerate(S):pair[i][j]+=w*s*r
    tests=0
    for i in range(n):
        M=m[i]/Z
        phi=(1-M)/((1+M)*z[i]);D=(1-phi*phi)/(1-x*x*phi*phi)
        assert 0<=D<=t(deg[i])
        near={i}
        for R in range(1,n):
            total=sum(pair[i][j]/Z-M*m[j]/Z for j in range(n) if j not in near)
            bound=4*z[i]*x**R*M*D/(1-x*x)
            if 0<max(deg)<=4:bound*=t(max(deg)-1)**(R-1)
            assert 0<=total<=bound,(E,R,total,bound)
            tests+=1
            near.update(set(v for e in E if near.intersection(e) for v in e))
    return tests
def weights(m):
    ref=Counter(frozenset(t[:t.index(0)]) for t in permutations(range(m)))
    p={s:F(a,factorial(m)) for s,a in ref.items()}
    mix=Counter()
    groups=[(F(1),[])] if m==1 else [(F(1),[(1,)])] if m==2 else [(F(1,3),[(1,2)]),(F(2,3),[(1,),(2,)])] if m==3 else [(F(1,3),[t,tuple({1,2,3}-set(t))]) for t in combinations((1,2,3),2)]
    for w,parts in groups:
        for b in product((0,1),repeat=len(parts)):
            mix[frozenset(i for part,x in zip(parts,b) if x for i in part)]+=w/2**len(parts)
    assert p==mix
for m in range(1,5):weights(m)
a=list(combinations(range(4),2));extra=[(5,[(0,1),(1,2),(2,3),(3,4),(2,3)]),(5,list(combinations(range(5),2))),(6,[(0,j) for j in range(1,6)])]
graphs=[(4,[e for e,v in zip(a,b) if v]) for b in product((0,1),repeat=len(a))]+extra
print(len(graphs),'graphs and',sum(run(n,E,c) for n,E in graphs for c in (False,True)),'exact comparisons. All grouping laws verified through 4.')
