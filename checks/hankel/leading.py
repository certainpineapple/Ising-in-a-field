"""Fixed-window leading terms directly from degree-23 table prefixes."""
from short import F, data, key
from math import prod
box=data('box41')['coeff']
plane=data('pressure46')['rows']
N=23
Y=F(2,3)
def ev(row):return sum(x*Y**i for i,x in enumerate(row))
def A(j):
    def term(i):
        return (j*sum(ev(box[key(j,h)][i]) for h in range(j-10,11))+
                (98-j*(21-j))*ev(box['10,10'][i])-98*ev(plane[i]))/i
    return [F(0)]+[term(i) for i in range(1,N+1)]
def mul(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def det(a,b,c):return sub(mul(a,c),mul(b,b))
a,b,c,d,e=map(A,range(3,8))
t=[sub(sub(x,y),sub(y,z)) for x,y,z in zip([a,b,c],[b,c,d],[c,d,e])]
D2=det(a,b,c)
D3=sub(sub(mul(a,det(c,d,e)),mul(b,sub(mul(b,e),mul(c,d)))),mul(c,sub(mul(c,c),mul(b,d))))
for name,s,i,val in [('D2',D2,11,F(-61,4096)),('D3',D3,23,F(213,8388608)),('T2',t[0],3,1),('T3',det(*t),11,F(-61,4096))]:
    assert all(x==0 for x in s[:i])
    assert s[i]/F(4,9)**i==val
    print(name,i,val)
