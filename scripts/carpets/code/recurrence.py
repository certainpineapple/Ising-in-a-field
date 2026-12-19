"""Two checks independent of subset enumeration. Work in rational arithmetic."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product,combinations
from math import comb
from pathlib import Path
import json

OUT=Path(__file__).resolve().parents[1]/'data'

def canonical(points):
    lo=tuple(map(min,zip(*points)))
    return tuple(sorted(set(tuple(x-y for x,y in zip(p,lo)) for p in points)))

def motifs(b,mask):
    d=len(next(iter(mask)))
    @cache
    def frequency(S):
        if len(S)==1:
            return F(1)
        same=0
        rhs=F()
        for delta in product(range(b),repeat=d):
            lifted=[tuple(x+y for x,y in zip(delta,p)) for p in S]
            if any(tuple(x%b for x in u) not in mask for u in lifted):
                continue
            new=canonical([tuple(x//b for x in u) for u in lifted])
            if new==S:
                same+=1
            else:
                rhs+=frequency(new)
        if same>=len(mask):
            raise ArithmeticError("noncontractive")
        return rhs/(len(mask)-same)
    return frequency

def degree_law(b,mask):
    d=len(next(iter(mask)))
    freq=motifs(b,mask)
    dirs=[tuple(s*int(i==j) for i in range(d)) for s in [-1,1] for j in range(d)]
    # Factorial moments give the full discrete distribution.
    mom=[sum(freq(canonical([(0,)*d,*c])) for c in combinations(dirs,k))
         for k in range(2*d+1)]
    law=[sum((-1)**(j-i)*comb(j,i)*mom[j] for j in range(i,2*d+1))
         for i in range(2*d+1)]
    if sum(law)!=1 or min(law)<0:
        raise ArithmeticError("invalid degree law")
    return law

def coefficients(d):
    a=3**d-1
    c=[F(1)]
    for i in range(d):
        h=3**i
        c=[(a*x-h*y)/(a-h) for x,y in zip([F()]+c,c+[F()])]
    return c

def cells(m,d):
    pts=[(0,)*d]
    mask=[z for z in product(range(3),repeat=d) if z!=(1,)*d]
    for _ in range(m):
        pts=[tuple(3*u+v for u,v in zip(p,z)) for p in pts for z in mask]
    return set(pts)

def count3(m):
    pts=cells(m,3)
    c=Counter(sum(w in pts for w in ((x-1,y,z),(x+1,y,z),(x,y-1,z),
                  (x,y+1,z),(x,y,z-1),(x,y,z+1))) for x,y,z in pts)
    return [F(c[i],len(pts)) for i in range(7)]

def evaluate_degree(d,mask):
    law=degree_law(3,mask)
    mean=sum(i*t for i,t in enumerate(law))
    return dict(degree_law=law,rho=mean/2,
                a1_q_half=(1-sum(x/2**j for j,x in enumerate(law)))/2)

def calculate(m,N):
    # Physical activity z=16t at q=1/2. Each conditioned root ratio has
    # integer coefficients in t. The original degree stays fixed.
    pts=sorted(cells(m,2))
    ids={v:i for i,v in enumerate(pts)}
    nbr=[[ids[p] for p in ((x+1,y),(x,y+1),(x-1,y),(x,y-1)) if p in ids]
         for x,y in pts]
    exponent=[4-len(adj) for adj in nbr]
    removed=[False]*len(nbr)
    def occ(i,n):
        c=1<<exponent[i]
        if n==1:
            return [0,c]
        f=[0,c]+[0]*(n-1)
        removed[i]=True
        for j in nbr[i]:
            if removed[j]: continue
            b=occ(j,n-1)
            for k in range(n,1,-1):
                f[k]+=3*sum(f[k-u]*b[u] for u in range(1,k))
            exponent[j]+=2
        for j in nbr[i]:
            if not removed[j]:
                exponent[j]-=2
        removed[i]=False
        g=[0,c]+[0]*(n-1)
        for k in range(2,n+1):
            g[k]=f[k]-sum(f[k-u]*g[u] for u in range(1,k))
        return g
    vals=[0]*(N+1)
    for i in range(len(pts)):
        v=occ(i,N)
        for j in range(1,N+1):
            vals[j]+=v[j]
    return [F(v,len(pts)*16**j) for j,v in enumerate(vals)]

def main():
    data={}
    for d in range(1,5):
        mask=set(product(range(3),repeat=d))-{(1,)*d}
        x=evaluate_degree(d,mask)
        x['filter']=coefficients(d)
        if x['rho']!=F(2*d*(3**(d-1)-1),2*3**(d-1)-1):
            raise ArithmeticError('edge density')
        data['center'+str(d)]=x
    mask={p for p in product(range(3),repeat=3) if p.count(1)<=1}
    data['Menger']=evaluate_degree(3,mask)
    law=[sum(w*x for w,x in zip(coefficients(3),col))
         for col in zip(*(count3(m) for m in range(1,5)))]
    if law!=data['center3']['degree_law']:
        raise ArithmeticError('independent four-level check')
    for k,v in data.items():
        print(k,'rho =',v['rho'],'a1 =',v['a1_q_half'],flush=True)
    N=8
    seq=[calculate(m,N) for m in (2,3,4)]
    D=[sum(x*w for w,x in zip(coefficients(2),col)) for col in zip(*seq)]
    a=[F(comb(2*n,n)-2*sum(comb(2*n,n+j)*D[j] for j in range(1,n+1)),4**n)
       for n in range(N+1)]
    ell=[v*4**n/comb(2*n,n) for n,v in enumerate(a)]
    if not all(0<=v<=u for u,v in zip(ell,ell[1:])):
        raise ArithmeticError('monotonicity')
    table=json.loads((OUT/'carpet_coefficients.json').read_text(encoding='utf-8'))
    for j in range(1,5):
        if F(table['a_j_at_q_half'][str(j)])!=a[j]:
            raise ArithmeticError('independent series check')
    data['carpet']={'q':'1/2','finite_D':seq,'D':D,'a':a,'ell':ell}
    print('a[1..8] =',list(map(str,a[1:])),flush=True)
    (OUT/'recurrence.json').write_text(json.dumps(data,indent=2,default=str)+'\n',encoding='utf-8')

if __name__=='__main__':
    main()
