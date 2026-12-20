"""Exact, low-order reproducibility checks for the d-dimensional Ising note.
Python >= 3.10, standard library only. Run python check.py. No network.
Each polynomial is in ascending powers. The code uses small finite boxes,
not the asymptotically faster recursive separator algorithm of the note.
"""
from pathlib import Path
from math import comb, factorial, prod, sqrt, log
from fractions import Fraction as Rat
from functools import cache
from collections import Counter
from itertools import product, combinations_with_replacement
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
def require(condition, label):
    if not condition:
        raise ArithmeticError(label)

def add(p, q, scalar=1):
    for k,c in q.items():
        p[k] += c*scalar
    return p

def mul(p, q):
    out = Counter()
    for i,b in p.items():
        if b:
            for j,c in q.items():
                out[i+j] += b*c
    return out

def dense(p, degree):
    require(all(0<=k<=degree or v==0 for k,v in p.items()), "degree")
    return [p[j] for j in range(degree+1)]

def value(p,y):
    a=0
    for v in reversed(p):
        a=a*y+v
    return a

@cache
def box(sides,n):
    # w counts occupied sites, v counts internal edges.  Unit sides removed.
    if 0 in sides:
        return [Counter() for _ in range(n+1)]
    if 1 in sides:
        return box(tuple(i for i in sides if i>1),n)
    V=prod(sides)
    previous=[sum(1<< (v-prod(sides[:i])) for i,b in enumerate(sides)
                  if (v//prod(sides[:i]))%b) for v in range(V)]
    Q=[Counter() for _ in range(n+1)]
    def walk(start,selected,k,edges):
        Q[k][edges]+=1
        if k<n:
            for u in range(start,V):
                walk(u+1,selected|(1<<u),k+1,edges+(previous[u]&selected).bit_count())
    walk(0,0,0,0)
    H=[Counter() for _ in range(n+1)]
    for j in range(1,n+1):
        add(H[j],Q[j],j)
        for h in range(1,j):
            add(H[j],mul(Q[h],H[j-h]),-1)
    return H

def axes(n,kmax):
    # R[j][k] groups translation classes of connected supports using k axes.
    R=[[Counter() for k in range(min(kmax,j-1)+1)] for j in range(n+1)]
    for k in range(min(kmax,n-1)+1):
        for a in combinations_with_replacement(range(2,n+1),k):
            span=sum(a)-k
            if span>=n:
                continue
            perm=factorial(k)//prod(factorial(v) for v in Counter(a).values())
            weights=Counter()
            for delta in product(range(3),repeat=k):
                b=tuple(sorted(v-w for v,w in zip(a,delta)))
                if 0 in b:
                    continue
                weights[b]+=perm*(-2)**delta.count(1)
            for b,factor in weights.items():
                if factor:
                    H=box(b,n)
                    for j in range(span+1,n+1):
                        add(R[j][k],H[j],factor)
    return R

def newton(R,d):
    rows=[[0]]
    for j in range(1,len(R)):
        p=Counter()
        for k,row in enumerate(R[j][:d+1]):
            for i,v in row.items():
                if v:
                    p[d*j-i]+=comb(d,k)*v
        rows.append(dense(p,d*j))
    return rows

def convert(D,d):
    """C_n=4^n a_n/2. Exact polynomial division, including a remainder test."""
    P=[[0]]
    for n in range(1,len(D)):
        C=Counter({0:comb(2*n,n)//2})
        for j in range(1,n+1):
            add(C,dict(enumerate(D[j])),-comb(2*n,n+j))
        row=[sum(C[k-i]*comb(n+i-1,i) for i in range(k+1)) for k in range((d-1)*n+1)]
        rec=mul(dict(enumerate(row)),{i:(-1)**i*comb(n,i) for i in range(n+1)})
        require(C==rec,(d,n,"remainder"))
        # H_r = [u^r](1+u)^(2dn) C_n((1+u)^-2)
        m=2*d*n
        H=[sum(v*comb(m-2*j,r) for j,v in C.items() if v) for r in range(m+1)]
        gam=[Rat(v,comb(2*n,n)//2*comb(m,r)) for r,v in enumerate(H)]
        require(all(v==0 for v in H[:n]) and H[n]>0,(d,n,"order at 1"))
        require(all(a<=b for a,b in zip(gam,gam[1:])) and gam[-1]==1,(d,n,"Bernstein"))
        require((gam[m-2*d]<1 and gam[m-2*d+1]==1),(d,n,"last plateau"))
        if d==1:
            require(row==[comb(2*n,n)//2],(d,n,"chain"))
        if d==3:
            require(all(abs(v)*3**k < 192**n*2**k for k,v in enumerate(row)),(d,n,"height"))
            M=1<<(9*n)
            W=value(row,M)
            recovered=[((2*W+M**k)//(2*M**k)+M//2)%M-M//2 for k in range(2*n+1)]
            require(row==recovered,(d,n,"balanced digits"))
        P.append(row)
    return P

def torus_root(d,n):
    """Independent check with one marked site, L=n+1. Only n=3 is used."""
    L=n+1
    V=L**d
    previous=[0]*V
    for a in range(V):
        for i in range(d):
            b=a+L**i if (a//L**i)%L!=L-1 else a-(L-1)*L**i
            previous[max(a,b)] |= 1<<min(a,b)
    Q=[Counter() for _ in range(n+1)]
    rooted=[Counter() for _ in range(n+1)]
    def walk(start,S,k,e):
        Q[k][d*k-e]+=1
        if S&1:
            rooted[k][d*k-e]+=1
        if k<n:
            for v in range(start,V):
                walk(v+1,S|(1<<v),k+1,e+(previous[v]&S).bit_count())
    walk(0,0,0,0)
    for j in range(1,n+1):
        for h in range(1,j):
            add(rooted[j],mul(Q[h],rooted[j-h]),-1)
    return [dense(q,d*j) for j,q in enumerate(rooted)]

def root(P,d,n):
    # Solve ell_n(y)^2 = 1/(8 d B_{n-1}) by rational bisection.
    B=Rat((2*n-1)*comb(2*n-2,n-1),4**(n-1))
    lo,hi=Rat(0),Rat(1)
    for _ in range(46):
        y=(lo+hi)/2
        ell=2*(1-y)**n*value(P[n],y)/comb(2*n,n)
        if 8*d*B*ell**2>1:
            lo=y
        else:
            hi=y
    return [str(lo),str(hi)],-log(float(hi))/4

def compare_bounds(P,d,candidate):
    n=len(P)-1
    def ell(i,y):
        return 2*(1-y)**i*value(P[i],y)/comb(2*i,i)
    lo,hi=Rat(0),Rat(1)
    for _ in range(44):
        y=(lo+hi)/2
        X=1+sum(Rat(comb(2*i,i),4**i)*ell(i,y) for i in range(1,n+1))
        if X**4>n+1:
            lo=y
        else:
            hi=y
    K=-log(float(hi))/4
    chosen=Rat(candidate,1000)
    return dict(N=n,Li_y_bracket=[str(lo),str(hi)],K_N=K,
                Li_lower=K*sqrt(1-1/sqrt(n+1)),
                corrected_lower=K*sqrt(1-float(ell(n,lo)**2)),
                critical_root=root(P,d,n)[1],fixed_y=str(chosen),
                fixed_lower=-log(float(chosen))/4*sqrt(1-float(ell(n,chosen)**2)))
def zero_field_example(D,P):
    # Reference p(K,0)=log(2)/2+2 Catalan/pi at Kc for d=2.
    # This display is floating point. The row computations above are exact.
    from decimal import Decimal as Dec, localcontext
    with localcontext() as ctx:
        ctx.prec=95
        K=(1+Dec(2).sqrt()).ln()/2
        y=(-4*K).exp()
        cat=Dec('0.915965594177219015054603514932384110774149374281672134266498')
        p=Dec(2).ln()/2+2*cat/Dec('3.14159265358979323846264338327950288419716939937510582097494')
        out=[]
        def J(a):
            term=1/(2*a)
            tot=term
            for k in range(330):
                term*=Dec(k+1)/(2*(a+k+1))
                tot+=term
            return tot
        for N in [6,12,24,46]:
            L=N+1
            high=2*K+Dec(2).ln()/L
            for j in range(1,L):
                a=Dec(j)/L
                W=(1-a)*(J(a)+J(2-a))/L
                high+=W*value(D[j],y)
            low=high-1/Dec(L)
            raw=2*K+Dec(2).ln()-sum(value(P[j],y)*((1-y)/4)**j/j for j in range(1,N+1))
            ell=2*(1-y)**N*value(P[N],y)/comb(2*N,N)
            R=Dec(2).ln()-sum(Dec(comb(2*j,j))/(2*j*4**j) for j in range(1,N+1))
            require(low<=p<=high and raw-ell*R<=p<=raw,"critical check")
            out.append(dict(N=N,raw_error=float(raw-p),raw_bound=float(ell*R),
                cheb_error=float(high-p),cheb_bound=float(1/Dec(L)),ell=float(ell)))
        return out

def main():
    base=(HERE/'pressure46.json').read_bytes()
    reference=json.loads(base)['rows']
    P2=convert(reference,2)
    R=axes(6,5)
    R7=axes(7,3)
    result={}
    for d in [1,2,3,4,5,6,10,20]:
        D=newton(R,d)
        if d<=3:
            long=newton(R7,d)
            require(long[:7]==D,("axes",d))
            D=long
        P=convert(D,d)
        if d==2:
            require(D==reference[:len(D)],"square rows vs repository")
        if d==3:
            require(P[1:4]==[[1,1,1],[3,6,9,8,7],[10,30,60,85,105,84,64]],"Li A.21")
        if d<=4:
            require(torus_root(d,3)==D[:4],("independent torus",d))
        result[d]=dict(D=D,P=P)
        if d>=2:
            n=len(D)-1
            bracket,estimate=root(P,d,n)
            result[d].update(n=n,y_bracket=bracket,K_display=estimate)
            print(f"d={d:2d} n={n}  lower K from critical field threshold ~ {estimate:.9f}")
    ex=zero_field_example(reference,P2)
    comparison={2:compare_bounds(P2,2,281),3:compare_bounds(result[3]['P'],3,480),
                4:compare_bounds(result[4]['P'],4,581)}
    print(comparison)
    data={'bound_displays':comparison,'reference_sha256':sha256(base).hexdigest(),
          'convention':'D[j][k] and P[n][k] are coefficients of y^k. Row 0 is a placeholder.',
          'axes':'R[j][k] sparse polynomial in v counting internal edges, up to j=6',
          'R':[[{str(i):b for i,b in sorted(q.items()) if b} for q in L] for L in R],
          'rows':result,'critical_square_float':ex}
    (HERE/'results.json').write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(ex)
    print("OK: 46 square rows transformed, 7 independently recalculated, 3 matched to A.21.")
    print("OK: four tori at L=4, six universal rows, exact divisibility and Bernstein tests.")
if __name__=='__main__':
    main()
