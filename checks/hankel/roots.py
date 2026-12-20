"""Certify sign changes of ten threshold equations, rational balls only."""
from short import F, Ball, data, X, key, cache
from math import comb
boxes={n:data('box'+str(n))['coeff'] for n in [27,41]}
@cache
def diffs(n,N):
    m=(5*n+2)//3+5
    q=(n+4)*(2*m+1-n-4)
    box=boxes[N]
    def poly(j):
        t=[F(0)]*(2*N+1)
        for a in range(1,N+1):
            b=box[f'{m},{m}'][a]
            row=[-x*(2*m+1-j) for x in b]
            for h in range(j-m,m+1):
                for i,x in enumerate(box[key(j,h)][a]):row[i]+=x
            for i,x in enumerate(row):t[i]+=x*j*X**a/a
        return t
    v=list(map(poly,range(n,n+4)))
    return [[x-y for x,y in zip(a,b)] for a,b in zip(v,v[1:])],2*q*X**(N+1)/((N+1)*(1-X))
def E(n,N,y):
    ds,r=diffs(n,N)
    def ev(row):
        s=Ball(0)
        for x in reversed(row):s=s*y+Ball(x)
        return s+Ball(0,r)
    a,b,c=map(ev,ds)
    t=b/a
    return (a*c-b*b)/(a*b*b*(Ball(1)-t*t))-Ball(F(1,4))
def fn(l,k,y):
    N=41 if l+k<=3 else 27
    if not k:return E(l,N,y)
    res=Ball(0)
    for i in range(k+1):
        n=l+i
        w=F((-1)**(k-i)*comb(k,i)*comb(n+k-1,k-1)*4**n,k*comb(2*n,n))
        res=res+Ball(w)*E(n,N,y)
    return res
for l,k,a,b in [(1,0,4203255437873,4),(2,0,4985534424820,2),(3,0,5276792307960,2),(4,0,5429621472866,8),
    (1,1,5930189065431,3),(2,1,5934802035583,4),(3,1,5935546861556,7),
    (1,2,5939418169404,6),(2,2,5936664758240,2),(1,3,5933913786245,7)]:
    b=a-a%10+b
    lo,hi=F(a,10**13),F(b,10**13)
    fn(l,k,Ball((lo+hi)/2,(hi-lo)/2))
    left,right=fn(l,k,Ball(lo)),fn(l,k,Ball(hi))
    assert left.x*right.x<0
    print(l,k,a,b,left.report(),right.report())
