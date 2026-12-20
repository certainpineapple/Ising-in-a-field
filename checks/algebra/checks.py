"""Independent finite checks. Python stdlib + sympy. No precomputed tables."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, gcd
from sympy import Rational, Poly, symbols, cyclotomic_poly, interpolate, cancel

def droplets(v,n,limit):
    sides=tuple(i*n for i in v)
    box=list(product(*(range(k) for k in sides)))
    # Internal deletions preserve surface iff each line retains just one nonempty interval
    # for j < min(sides); here tested by counting runs without using that shortcut.
    out=[]
    for j in range(limit+1):
        count=0
        for holes in combinations(box,j):
            S=set(box)-set(holes)
            wt=sum(c for i,c in enumerate(v) for pt in S
                   if pt[:i]+(pt[i]-1,)+pt[i+1:] not in S)
            count+=int(wt==len(v)*prod(v)*n**(len(v)-1))
        out.append(count)
    C=2**len(v)
    d=len(v)
    pred=[1,C,C*d+C*(C-1)//2,C*(d+d*(d-1)//2)+C*(C-1)*d+C*(C-1)*(C-2)//6]
    assert out==pred[:limit+1]
    print('fixed box',v,n,out)

def axis(m,X,Z,B):
    if m==0:return [0]*(B+1)
    D=2**m
    u=[F(X)**a.bit_count()*F(Z)**(a&~(a<<1)).bit_count() for a in range(D)]
    h=[[F(0)]*D for i in range(B+1)]
    lam=[0]*(B+1)
    # right vector normalized on empty column
    h[0][0]=lam[0]=F(1)
    for j in range(B+1):
        for a in range(D):
            if a==j==0:continue
            val=sum(u[t]*h[j-k][t] for t in range(D) if a!=t and (k:=(t&~a).bit_count())<=j)
            if a==0:lam[j]=val
            else:h[j][a]=(val-sum(lam[k]*h[j-k][a] for k in range(1,j+1)))/(1-u[a])
    out=[F(0)]
    for i in range(1,B+1):
        out.append(lam[i]-sum(k*out[k]*lam[i-k] for k in range(1,i))/F(i))
    return out
def poles(b,X=2):
    z=symbols('z')
    den=1
    for k in range(1,b+1):
        for l in range(1,k+1):
            if k+2*l-2>b: continue
            d=gcd(k,l)
            pol=cyclotomic_poly(d,z).subs(z,X**(k//d)*z**(l//d))*(-1 if d==1 else 1)
            den*=pol**(2*b-1 if k==l==1 else b-k-2*l+3)
    D=Poly(den,z)
    gens=[]
    for a in range(1,D.degree()+5):
        f=axis(b,X,a,b)[b]-axis(b-1,X,a,b)[b]
        gens.append((a,D.eval(a)*Rational(f)))
    N=Poly(interpolate(gens,z),z)
    assert N.degree()==D.degree() and N.gcd(D).degree()==0
    z0=Rational(1,X**b)
    lead=cancel(-X**b*N.eval(z0)/D.diff().eval(z0))
    w=Rational(1,X)
    assert lead==(1-w**b)**(2*b-2)/prod((1-w**j)**4 for j in range(1,b))
    print('axis',b,X,D.degree(),lead)

def spin(m,r,B,J):
    # Variables s=tanh Ky and x=tanh H. T=r^N prod(1+s XX)prod(1+x X).
    # Compute lambda and log lambda bidegree by bidegree; no diagonalization at roots.
    n=1<<m
    D=[F(r)**k.bit_count() for k in range(n)]
    layers=[(1,0,3<<i) for i in range(m-1)]+[(0,1,1<<i) for i in range(m)]
    cache={}
    lam={}
    log={}
    for b in range(B+1):
      for h in range(2*J+1):
        if b+h==0:
            lam[0,0]=F(1)
            log[0,0]=F(0)
            cache[0,0]=[[F(1)]+[F(0)]*(n-1)]*(len(layers)+1)
            continue
        V=[F(0)]*n
        vecs=[V]
        for i,(db,dh,mask) in enumerate(layers):
            if db<=b and dh<=h:
                L=cache[b-db,h-dh][i]
                V=[a+L[x^mask] for x,a in enumerate(V)]
            vecs.append(V)
        lam[b,h]=V[0]
        U=[F(0)]+[D[i]*V[i] for i in range(1,n)]
        lg=lam[b,h]
        for k in range(b+1):
          for l in range(h+1):
            if (k,l) in [(0,0),(b,h)] or not lam[k,l]:continue
            U=[a-lam[k,l]*v for a,v in zip(U,cache[b-k,h-l][0])]
            lg-=F(b+h-k-l,b+h)*lam[k,l]*log[b-k,h-l]
        U=[F(0)]+[U[i]/(1-D[i]) for i in range(1,n)]
        cache[b,h]=[[a+v for a,v in zip(row,U)] for row in vecs]
        log[b,h]=lg
    return [log[b,2*J]-(F(2,3)*log[b,2] if J==2 else 0) for b in range(1,B+1)]

def val(x,p):
    if not x:return 999
    a=abs(x.numerator);b=x.denominator;l=0
    while a%p==0:a//=p;l+=1
    while b%p==0:b//=p;l-=1
    return l
def response(q,r,p,B,J):
    f=[x-y for x,y in zip(spin(B+1,r,B,J),spin(B,r,B,J))]
    v=[val(x,p) for x in f]
    print('q,r,p,j',q,r,p,J,v)
    assert all(x>=0 for x in v[:-1]) and v[-1]==-1
    if J==1:assert val(f[-1]*(1-r**q)-4*F(r,1-r*r)**4,p)>0
if __name__=='__main__':
    for v,n,L in [((1,1),5,3),((1,1,1),4,3),((1,1,2),3,2),((1,1,1,1),3,2)]:
        droplets(v,n,L)
    for b in range(1,6):poles(b)
    response(3,2,7,4,1)
    response(4,5,13,6,2)
