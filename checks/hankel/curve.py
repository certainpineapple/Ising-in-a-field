"""Five-layer threshold check by direct Taylor coefficient convolution."""
from short import F,data,key
from math import prod
from functools import cache
import numpy as np
def C(n):return np.array([F(n),0,0,0,0],dtype=object)
def mul(*args):
    a=C(1)
    for b in args:a=np.convolve(a,b)[:5]
    return a
def choose(a,b):return prod(F(a-j,j+1) for j in range(b))
def power(v,a):
    assert v[0] and (v[0]==1 or isinstance(a,int))
    z=v/v[0]-C(1)
    return sum((mul(*([z]*n))*choose(a,n) for n in range(5)),C(0))*v[0]**a
Y=C('3/5');Y[1]=1
def ev(row):
    return np.array([sum(F(a)*choose(i,j)*Y[0]**(i-j) for i,a in enumerate(row) if i>=j) for j in range(5)],dtype=object)
box=data('box41')['coeff']
def Bseries(L):
    u=[]
    for i in range(L,L+5):
        t=sum((ev(box[key(L,h)][i])-ev(box['10,10'][i]) for h in range(-2,L+3)), C(0))
        u.append(mul(t,power(mul(2*Y,C(1)-Y),-L))*F(L,i))
    assert all(u[0]==C(1))
    u[0]=C(0)
    return [sum((conv(n,k,u)*choose(F(-2,L),k) for k in range(n+1)),C(0)) for n in range(5)]
def conv(n,k,u):
    if not k:return C(int(n==0))
    return sum((mul(u[i],conv(n-i,k-1,u)) for i in range(1,n+1)),C(0))
B=Bseries(5)
assert np.array_equal(B,Bseries(6))
print('B',*[v[0] for v in B])
B[0]=C(0)
layers=data('family_numerators')['layers']
G={}
for j,layer in enumerate(layers):
    den=mul(power(Y,-j-2),power(C(1)-Y,-1))*F(1,4**(3*j+1)*layer['denominator'])
    for r,row in enumerate(layer['rows']):
        val=mul(den,sum((ev(p)*2**int(s) for s,p in row.items()),C(0)))
        for n in range(-2*j,9-2*j):
            a=r-j//4
            t=sum((-1)**i*choose(a,i)*choose(6*j+2-a,n+2*j-i) for i in range(n+2*j+1))
            G[j,n]=G.get((j,n),C(0))+val*t
T={}
for (j,n),v in G.items():
    for k in range(5-j):
        for h in range(k+1):
            p=n-2*h
            if p>4:continue
            for i in range(k,5-j):
                t=mul(v,conv(i,k,B))*choose(F(2*n-1,4),k)*choose(k,h)*(-1)**h
                T[j+i,p]=T.get((j+i,p),C(0))+t
assert all(all(v==0) for (j,n),v in T.items() if n<0)
print('constant',*[T[j,0][0] for j in range(5)])
def solve(y):
    co=[T[i,0] if y else np.array([T.get((i,j),C(0))[0] for j in range(5)],dtype=object) for i in range(5)]
    assert co[0][0]==0
    r=C(0)
    for n in range(1,5):
        r[n]=-sum(co[i][j]*mul(*([r]*j))[n-i] for i in range(n+1) for j in range(5))/co[0][1]
    return r
print('Y* - 3/5',*solve(True))
print('d',*solve(False))
