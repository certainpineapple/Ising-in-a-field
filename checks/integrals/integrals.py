"""Local checks for the integral representations in A25. Python 3.10+ and numpy."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, exp, log, isclose
import numpy as np

def digit(a,base,j):
    return (a//base**j)%base

def binomial(n,k):
    base=1<<(n+1)
    return digit((1+base)**n,base,k)

def arith_gcd(a,b):
    z=1<<(a+b+1)
    U=(z**(a*b)-1)//(z**a-1)
    V=(z**(a*b)-1)//(z**b-1)
    return digit(U*V,z,b*(a-1))

def arith_hw_small(n):
    c=binomial(2*n,n)
    # GCD itself is tested separately. Avoid growing z^(a*b) on huge arguments.
    G=gcd(c,1<<c)
    l=c+1
    return (G**l-1)//((1<<l)-1)%((1<<l)-1)

def integer_checks():
    for a,b in product(range(1,10),repeat=2):
        assert arith_gcd(a,b)==gcd(a,b)
    for n in range(8):
        assert arith_hw_small(n)==n.bit_count()
    for n in range(1,25):
        for j in range(n+1):
            assert binomial(n,j)==comb(n,j)
    for b in range(1,12):
        for f in range(1<<b):
            block=(2**b-1)*(2**b-f+1)
            assert block.bit_count()==b*(1+(f==0))
            assert block<2**(2*b)
    for R in range(2,12):
        b=(R**4+1).bit_length()
        U=count=0
        for i,j in product(range(R),repeat=2):
            f=(i*i-j)**2
            count+=int(f==0)
            U+=((1<<b)-1)*((1<<b)-f+1)<<(2*b*(i+R*j))
        assert U.bit_count()//b-R*R==count
    print("PASS arithmetic gates, packing and bit counts")

def finite_box(L,a):
    V=L*L
    B=(L*(L-1),L*(L-1),V)
    A=0
    Z=0.
    theta=[.5*log(x/L) for x in a]
    edges=[[(j,j+step) for j in range(V) if j//step%L!=L-1] for step in [1,L]]
    for sigma in product((-1,1),repeat=V):
        r=[sum(sigma[j]==sigma[k] for j,k in E) for E in edges]+[sigma.count(1)]
        m=1
        for x,b,k in zip(a,B,r):
            m*=x**k*L**(b-k)
        A+=m
        Z+=exp(sum(w*sum(sigma[j]*sigma[k] for j,k in E)
                   for w,E in zip(theta,edges))+theta[2]*sum(sigma))
    value=(log(A)-.5*sum(b*log(x*L) for x,b in zip(a,B)))/V
    assert abs(value-log(Z)/V)<1e-12
    print("PASS finite box L",L,"pressure",round(value,12))

def torus(L,mx):
    V=L*L
    Z=[Counter() for _ in range(mx+1)]
    nxt=[((i+1)%L+i//L*L,(i+L)%V) for i in range(V)]
    for n in range(1,mx+1):
        for obj in combinations(range(V),n):
            # For an occupied set, count occupied -> empty directed edges.
            u=sum(nxt[j][0] not in obj for j in obj)
            v=sum(nxt[j][1] not in obj for j in obj)
            Z[n][u,v]+=1
    out=[{}]
    for n in range(1,mx+1):
        Q=Counter({key:F(v,V) for key,v in Z[n].items()})
        for k in range(1,n):
            for (i,j),v in out[k].items():
                for (x,y),w in Z[n-k].items():
                    Q[i+x,j+y]-=F(k,n)*v*w
        out.append({k:v for k,v in Q.items() if v})
    return out

def cheb():
    c=torus(9,3)
    assert c==torus(10,3)==torus(11,3)
    assert c[1]=={(1,1):F(1)}
    assert c[2]=={(1,2):F(1),(2,1):F(1),(2,2):F(-5,2)}
    for n,P in enumerate(c[1:],1):
        a=Counter()
        for (r,s),b in P.items():
            for i,j in product(range(r+1),range(s+1)):
                a[i,j]+=b*F(comb(2*r,r-i)*comb(2*s,s-j)*(1+(i!=0))*(1+(j!=0)),4**(r+s))
        assert max(map(abs,a.values()))<=F(4,n)
        def T(m,x):
            u,v=F(1),x
            for _ in range(m):
                u,v=v,2*x*v-u
            return u
        for x,y in product((F(0),F(1,5),F(3,4),F(1)),repeat=2):
            assert sum(x**i*y**j*b for (i,j),b in P.items())==sum(T(i,2*x-1)*T(j,2*y-1)*b for (i,j),b in a.items())
    print("PASS 2D torus coefficients through X^3 at L=9,10,11 and Chebyshev conversion")

def double_demo(N):
    # Toy analytic continuation f(j)=2^-j. Here the scale 0.05 is chosen
    # for an observable correction, not for a full Ising integer expression.
    z,w=np.polynomial.legendre.leggauss(N)
    s=1+z[:,None]/2
    u=(1+z[None,:])/2
    q=np.cos(np.pi*s)**2
    r=np.sin(2*np.pi*s)
    def val(d):
        x=q+d
        m=s-np.arctan(r/(2*q+d))/np.pi
        Y=np.sqrt(np.pi)*np.e/x*np.exp(-1/x)*2.**(-m)
        dmd=r/np.pi/((2*q+d)**2+r*r)
        return Y,Y*((1-x)/x**2-np.log(2)*dmd)
    d=.05*np.exp(1-1/u)
    Z=val(.05)[0]-val(d)[1]*d/u**2
    # symmetry under s -> s+1 reduces integral on all 16 cells to one.
    return (w@Z@w)/4 * (1-2**-16)*2


def grid_tests():
    # Integer arithmetic vs. ordinary Boltzmann/probability weights.
    # B0 and B1 in Z^2 only, not the full sequence of expanding boxes.
    for side in (1,3):
        v=side*side
        root=v//2
        edges=[(x,x+k) for x in range(v) for k in (1,side) if x//k%side<side-1]
        e=len(edges)
        boundary=[4-sum(x in edge for edge in edges) for x in range(v)]
        spins=Counter()
        bonds=Counter()
        for sig in product((-1,1),repeat=v):
            b=sum(sig[x]!=sig[y] for x,y in edges)
            spins[b,sig[root]*sum(m*s for m,s in zip(boundary,sig))]+=1
        for flags in product((0,1),repeat=e):
            graph=[set() for _ in range(v)]
            for ok,(x,y) in zip(flags,edges):
                if ok:
                    graph[x].add(y)
                    graph[y].add(x)
            seen={root}
            todo=[root]
            while todo:
                for y in graph[todo.pop()]:
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            bonds[sum(flags),sum(boundary[x] for x in seen)]+=1
        for N,correct in zip((8,16,32,64),((1,3,7,15) if v==1 else (2,5,10,20))):
            cut_I=[]
            cut_b=[]
            for a in range(N):
                t=a/N
                K=np.arctanh(t)
                C=Z=B=0
                z=c=prob=0.
                for (b,corr),mult in spins.items():
                    w=mult*(N-a)**b*(N+a)**(e-b)
                    C+=w*corr
                    Z+=w
                    w0=mult*exp(K*(e-2*b))
                    z+=w0
                    c+=corr*w0
                for (b,m),mult in bonds.items():
                    B+=mult*m*a**b*(N-a)**(e-b)
                    prob+=mult*m*t**b*(1-t)**(e-b)
                assert isclose(a*C/(N*Z),t*c/z,abs_tol=1e-12)
                assert isclose(a*B/N**(e+1),t*prob,abs_tol=1e-12)
                if a*C<N*Z:
                    cut_I.append(a)
                if a*B<N**(e+1):
                    cut_b.append(a)
            assert max(cut_I)==max(cut_b)==correct
    print("PASS finite-set tests B0,B1, 2D dyadic grids 8 to 64 (240 points)")

def rounding_tests():
    def rnd(x,t):
        return x-np.arctan(np.sin(2*np.pi*x)/(1+np.cos(2*np.pi*x)+t))/np.pi
    for a,b in product(range(64),range(1,30)):
        x=(a+.5)/b-.5
        assert abs(rnd(x,1e-12)-a//b)<1e-9
        assert abs(rnd(x,.02)-x)<=.5
    print("PASS analytic rounding for 1856 integer divisions")

def residue_demo():
    # Test only the signs, differential and constant of the two-contour identity.
    # F(z)=2^(-z). A larger analytic height avoids unresolvable narrow contours.
    x,w=np.polynomial.legendre.leggauss(256)
    total=0.
    for j in range(1,17):
        s=j+x/2
        rho=.15*np.cos(np.pi*s)**2
        drho=-.15*np.pi*np.sin(2*np.pi*s)
        z=s+1j*rho
        P=np.pi*2.**(-z)/np.tan(np.pi*z)
        value=w@(-np.imag(P*(1+1j*drho))/np.pi)/2
        assert isclose(value,2.**(-j),rel_tol=1e-11,abs_tol=1e-15)
        total+=value
    print("PASS paired contours, test series, 16 cells, error",abs(total-(1-2**-16)))

if __name__=="__main__":
    grid_tests()
    rounding_tests()
    residue_demo()
    integer_checks()
    finite_box(2,(2,3,1))
    finite_box(3,(4,5,7))
    cheb()
    for N in (64,128,256):
        val=double_demo(N)
        print("test series, quadrature order",N,"result",val,"error",abs(val-(1-2**-16)))
    assert isclose(val,1-2**-16,rel_tol=0,abs_tol=1e-10)
