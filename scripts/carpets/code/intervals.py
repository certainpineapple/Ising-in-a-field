"""Outward decimal enclosures. No floating point is used in a bound."""
from fractions import Fraction as F
from pathlib import Path
from math import comb
import json

OUT=Path(__file__).resolve().parents[1]/'data'
def log_series(x,n=48):
    w=(x-1)/(x+1)
    if not F(0)<=w<=F(1,3):
        raise ValueError(x)
    v=2*sum(w**(2*i+1)/(2*i+1) for i in range(n))
    return v,v+2*w**(2*n+1)/((2*n+1)*(1-w*w))
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def scale(a,x):
    return tuple(sorted([a[0]*x,a[1]*x]))
def ln(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<F(2)**k: k-=1
    return add(log_series(x/F(2)**k),scale(log_series(F(2)),k))
def text(a,d=14):
    N=10**d
    def fmt(v):
        return ('-' if v<0 else '')+str(abs(v)//N)+'.'+str(abs(v)%N).zfill(d)
    return [fmt(a[0]*N//1),fmt(-(-a[1]*N//1))]
def reciprocal(I):
    if I[0]<=0: raise ValueError(I)
    return 1/I[1],1/I[0]

def integration(j,z,L,r=58):
    # Positive expansion in 1-s**L for 0<=s<=1.
    f=[z**(j+i*L)/(j+i*L)-z**(2*L-j+i*L)/(2*L-j+i*L) for i in range(r)]
    a=F()
    for i in range(r):
        a+=f[0]*(i+1)/2**(i+2)
        f=[u-v for u,v in zip(f,f[1:])]
    return a,a+F(r+2,2**(r+1))*z**j/j

def pressure(D,a,N,z):
    L=N+1
    x=4*z/(1+z)**2
    base=add(scale(ln(2),F(4,5)),scale(ln(1/z),F(1,2)))
    acc=add(base,scale(ln(1+z**L),F(1,L)))
    for j in range(1,L):
        acc=add(acc,scale(integration(j,z,L),D[j]))
    tail=2*z**L/((1+z**L)*L)
    acc=acc[0]-tail,acc[1]
    raw=add(base,ln(1+z))
    sub=sum(a[j]*x**j/(2*j) for j in range(1,L))
    b=[F(comb(2*j,j),4**j) for j in range(L)]
    R=ln(1+z)[1]-sum(b[j]*x**j/(2*j) for j in range(1,L))
    raw=raw[0]-sub-a[N]/b[N]*R,raw[1]-sub
    lo,hi=max(raw[0],acc[0]),min(raw[1],acc[1])
    if lo>hi: raise ArithmeticError('disjoint')
    return dict(raw=text(raw,18),accelerated=text(acc,18),both=text([lo,hi],18))

def main():
    t=F(2339,4000)
    hi=scale(ln(F(1000,189)),F(1,2))
    lo=scale(ln((1+t)/(1-t)),F(1,2))
    bounds=dict(K=[text(lo)[0],text(hi)[1]],
                T=[text(reciprocal(hi))[0],text(reciprocal(lo))[1]])
    if not F(1200474,10**6)<1/hi[1]<1/lo[0]<F(1493317,10**6):
        raise ArithmeticError('printed endpoints')
    data=json.loads((OUT/'recurrence.json').read_text(encoding='utf-8'))['carpet']
    D,a=[list(map(F,data[k])) for k in ['D','a']]
    for z in [F(1),F(1,4),F(1,100)]:
        for n in [4,8]:
            v=pressure(D,a,n,z)
            bounds[f'z={z},N={n}']=v
            print(z,n,v['both'])
    print(bounds['K'],bounds['T'])
    (OUT/'intervals.json').write_text(json.dumps(bounds,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':
    main()
