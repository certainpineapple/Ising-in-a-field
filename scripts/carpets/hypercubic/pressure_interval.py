"""Certified isotropic pressure intervals at rational y and z. Standard library.
For instance python pressure_interval.py --d 3 --n 7 --y 2/5 --z 1/2
Run check.py first for tables. The estimates include all series truncation errors.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import argparse, json
from check import value, require

def add(A,B): return (A[0]+B[0],A[1]+B[1])
def scale(A,c):
    a,b=A[0]*c,A[1]*c
    return (min(a,b),max(a,b))
def log_series(x,steps=44):
    # Only 1 <= x <= 2.
    w=(x-1)/(x+1)
    require(0<=w<=F(1,3),"log range")
    part=2*sum(w**(2*j+1)/(2*j+1) for j in range(steps))
    rem=2*w**(2*steps+1)/((2*steps+1)*(1-w*w))
    return part,part+rem
def log_bounds(x):
    require(x>0,"positive input")
    n=x.numerator.bit_length()-x.denominator.bit_length()
    a=x/(F(2)**n)
    if a<1:
        a*=2
        n-=1
    return add(log_series(a),scale(log_series(F(2)),n))

def weight(L,j,z,m=60):
    # (1+t)^-2 = sum_{k>=0} (k+1)(1-t)^k / 2^(k+2).
    # Omitted positive terms sum to at most (m+2)/2^(m+1).
    def primitive(r):
        return z**r/r
    diff=[primitive(j+L*i)-primitive(2*L-j+L*i) for i in range(m)]
    val=F(0)
    for k in range(m):
        val+=(k+1)*diff[0]/2**(k+2)
        diff=[a-b for a,b in zip(diff,diff[1:])]
    err=F(m+2,2**(m+1))*primitive(j)
    return (val,val+err)

def bounds(rows,d,N,y,z):
    require(isinstance(y,F) and isinstance(z,F) and 0<y<=1 and 0<z<=1,"rational y,z in (0,1]")
    require(1<=N<len(rows['D']),"order unavailable")
    L=N+1
    x=4*z/(1+z)**2
    v=[F(1)]+[value(row,y) for row in rows['D'][1:N+1]]
    a=[F(1)]+[F(2,4**n)*(1-y)**n*value(rows['P'][n],y) for n in range(1,N+1)]
    b=[F(comb(2*n,n),4**n) for n in range(N+1)]
    ell=a[N]/b[N]
    base=add(scale(log_bounds(1/y),F(d,4)),scale(log_bounds(1/z),F(1,2)))
    new=add(base,scale(log_bounds(1+z**L),F(1,L)))
    for j in range(1,L):
        new=add(new,scale(weight(L,j,z),v[j]))
    new=(new[0]-2*z**L/(L*(1+z**L)),new[1])
    logterm=log_bounds(1+z)
    p0=add(base,logterm)
    pa=sum(a[n]*x**n/(2*n) for n in range(1,L))
    pb=sum(b[n]*x**n/(2*n) for n in range(1,L))
    raw=(p0[0]-pa-ell*(logterm[1]-pb),p0[1]-pa)
    inter=(max(raw[0],new[0]),min(raw[1],new[1]))
    require(inter[0]<=inter[1],"intervals do not intersect")
    return {'direct':raw,'cheb':new,'intersection':inter}

def display(I,digits=10):
    # Exact outward decimal rounding. No binary floating point.
    q=10**digits
    def fmt(t):
        return ('-' if t<0 else '')+str(abs(t)//q)+'.'+str(abs(t)%q).zfill(digits)
    return '['+fmt((I[0]*q)//1)+', '+fmt(-((-I[1]*q)//1))+']'

def example(rows,d,N,y,z):
    ans=bounds(rows,d,N,y,z)
    print(f'd={d}  N={N}  y={y}  z={z}')
    for k,I in ans.items():print(k,display(I))

if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--d',type=int,default=3)
    arg.add_argument('--n',type=int,default=7)
    arg.add_argument('--y',type=F,default=F(2,5))
    arg.add_argument('--z',type=F)
    args=arg.parse_args()
    from check import newton, axes, convert
    cached=json.loads(Path(__file__).with_name('results.json').read_text(encoding='utf8'))['rows']
    if args.d<1 or args.n<1:
        arg.error("d,n must be positive")
    row=cached.get(str(args.d))
    if row is None or len(row['D'])<=args.n:
        if args.n>6:
            arg.error('Use n <= 6 for arbitrary d or n <= 7 for d=1,2,3 in the demo.')
        D=newton(axes(args.n,args.n-1),args.d)
        row={'D':D,'P':convert(D,args.d)}
    for s in ([args.z] if args.z is not None else [F(1),F(1,2),F(1,4)]):
        example(row,args.d,args.n,args.y,s)
