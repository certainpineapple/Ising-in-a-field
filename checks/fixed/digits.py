"""Exact recovery of pattern frequencies for arbitrary digit rules, compared with direct counting."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as cache
def test(B,A,g,patterns):
    d=len(next(iter(A)))
    zero=(0,)*d
    a=len(A)
    def normal(S):
        lo=tuple(map(min,zip(*S)))
        return tuple(sorted({tuple(v-t for v,t in zip(x,lo)) for x in S}))
    @cache(None)
    def children(S):
        out={}
        for delta in product(range(B),repeat=d):
            w=[tuple(x+y for x,y in zip(z,delta)) for z in S]
            if not all(tuple(x%B for x in z) in A for z in w):continue
            t=normal([tuple(x//B for x in z) for z in w])
            out[t]=out.get(t,0)+1
        return out
    @cache(None)
    def freq(S):
        if len(S)==1:return F(1)
        c=children(S)
        return sum((v*freq(t) for t,v in c.items() if t!=S),F(0))/(a-c.get(S,0))
    coeff=[1]
    for c in g:
        coeff=[a*l-c*r for l,r in zip([0]+coeff,coeff+[0])]
    sets=[{zero}]
    for i in range(len(g)+1):
        sets.append({tuple(x*B+y for x,y in zip(w,v)) for w in sets[-1] for v in A})
    for S in patterns:
        S=normal(S)
        def count(C):
            return F(sum(all(tuple(x+u-z for x,u,z in zip(t,v,S[0])) in C for v in S) for t in C),len(C))
        avs=[count(C) for C in sets]
        for k in range(2):
            assert sum(w*v for w,v in zip(coeff,avs[k:]))/sum(coeff)==freq(S)
    print(B,a,g,'weights',*[str(F(w,sum(coeff))) for w in coeff],len(patterns),'patterns verified')
def patterns(d):
    from itertools import combinations
    V=list(product(range(2),repeat=d))
    return [C for k in [2,3] for C in combinations(V,k)]
test(3,set(product(range(3),repeat=2))-{(1,1)},[3,1],patterns(2))
test(3,{v for v in product(range(3),repeat=3) if v.count(1)<2},[8,3,1],patterns(3)[::13])
test(2,{(0,0),(1,0),(0,1)},[1,0,1],patterns(2))
