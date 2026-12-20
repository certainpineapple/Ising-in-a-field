"""Independent interval re-evaluation from c03c196 data only. Python standard library."""
import json
from pathlib import Path
from fractions import Fraction as F
from functools import cache
root=Path(__file__).resolve().parent/'data'
def data(name):return json.loads((root/(name+'.json')).read_text('utf8'))
X=F(1,64)
class Ball:
    def __init__(self,x,r=0): self.x,self.r=F(x),F(r)
    def __add__(a,b): return Ball(a.x+b.x,a.r+b.r)
    def __sub__(a,b): return Ball(a.x-b.x,a.r+b.r)
    def __mul__(a,b): return Ball(a.x*b.x,abs(a.x)*b.r+abs(b.x)*a.r+a.r*b.r)
    def __truediv__(a,b):
        g=abs(b.x)-b.r
        assert g>0
        return a*Ball(1/b.x,b.r/(g*abs(b.x)))
    def report(a):
        assert a.r<abs(a.x)
        return '%.10g (radius < %.3g)'%(a.x,2*a.r)
class Jet:
    def __init__(self,p,h):self.p,self.h=p,h
    def __add__(a,b):return Jet(a.p+b.p,a.h+b.h)
    def __sub__(a,b):return Jet(a.p-b.p,a.h-b.h)
    def __mul__(a,b):return Jet(a.p*b.p,a.p*b.h+a.h*b.p)
    def __truediv__(a,b):return Jet(a.p/b.p,(a.h*b.p-a.p*b.h)/(b.p*b.p))
def num(n):return Jet(Ball(n),Ball(0))
def det(s,b):
    if b==1:return s[0]
    if b==2:return s[0]*s[2]-s[1]*s[1]
    a,c,d,e,f=s
    return a*(d*f-e*e)-c*(c*f-d*e)+d*(c*e-d*d)
def key(j,h):return '%d,%d'%tuple(sorted([abs(j-h),abs(h)],reverse=True))
def calculate(Y):
    def series(rows):
        p=h=0
        for j,row in enumerate(rows[1:],1):
            t=0
            for a in row[::-1]:t=t*Y+a
            p+=t*X**j/j
            h-=2*t*X**j
        r=X**len(rows)/(1-X)
        return Jet(Ball(p,r/len(rows)),Ball(h,2*r))
    box=data('box41')['coeff']
    @cache
    def cyl(k):return series(box[k])
    P=series(data('pressure46')['rows'])
    v=[]
    for j in range(3,8):
        t=sum((cyl(key(j,h)) for h in range(j-10,11)),num(0))
        v.append((num(j)*t+num(98-j*(21-j))*cyl('10,10'))/num(98)-P)
    u=[a-b-b+c for a,b,c in zip(v,v[1:],v[2:])]
    for b in (2,3):
        err=det(v[:2*b-1],b)/det(u,b-1)
        print(Y,b,err.p.report(),err.h.report())
if __name__=='__main__':
    for y in ['1/4','2/3','9/10']:calculate(F(y))
