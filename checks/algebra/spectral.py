"""Small reproducible checks of identities, never a proof of independence."""
from fractions import Fraction as F
from math import comb
import json
import numpy as np

def verify_torus():
    c = {(1,0):3, (0,1):-2, (1,1):5, (2,0):-7, (0,3):4, (2,3):6}
    scale = 16
    b = {(i,j): F(-(i+j)*v, 2*scale**(i+j)*comb(i+j,i)) for (i,j),v in c.items()}
    lower = 1 - 2*sum(abs(v) for v in b.values())
    assert lower > 0
    for (i,j),v in c.items():
        assert -2*b[i,j]*scale**(i+j)*comb(i+j,i)/(i+j) == v
    phase = 2*np.pi*np.arange(128)/128
    t,u = np.meshgrid(phase,phase,indexing='ij')
    density = 1+2*sum(float(a)*np.cos(i*t+j*u) for (i,j),a in b.items())
    assert abs(density.mean()-1)<1e-13 and density.min() > 0
    err = []
    for x,y in ((.008,-.015),(-.013,.016),(.005,.002),(-.025,-.007)):
        assert scale*(abs(x)+abs(y)) < 1
        P = abs(1-scale*(x*np.exp(1j*t)+y*np.exp(1j*u)))**2
        v = (np.log(P)*density).mean()
        exact = sum(a*x**i*y**j for (i,j),a in c.items())
        err.append(float(abs(v-exact)))
    assert max(err) < 2e-13
    return {'terms':len(c),'density_lower_bound':str(lower),'max_quadrature_error':max(err)}

def ring_weights():
    # A four-site cycle only checks the identities preceding the infinite-volume lower bound.
    # High-field monomials y**m X**j.  A bond mismatch contributes exp(-2 K).
    q = [dict() for i in range(5)]
    for a in range(16):
        bits = [(a>>i)&1 for i in range(4)]
        m = sum(i!=j for i,j in zip(bits,bits[1:]+bits[:1]))//2
        j = sum(bits)
        q[j][m] = q[j].get(m,0)+1
    assert q==[{0:1},{1:4},{1:4,2:2},{1:4},{0:1}]
    return q

def verify_ring():
    q = ring_weights()
    y=F(3,7)
    def v(p): return sum(c*y**m for m,c in p.items())
    X=F(2,9)
    w=4*X/(1+X)**2
    coeff=[v(p) for p in q]
    Z=sum(p*X**j for j,p in enumerate(coeff))
    M=1-F(2,4)*sum(j*p*X**j for j,p in enumerate(coeff))/Z
    # Divide Q by (1+X)^4, giving (1-w*s1)(1-w*s2).
    A=1-y
    B=(1-y)**2/8
    assert Z == (1+X)**4*(1-A*w+B*w**2)
    assert M == (1-X)/(1+X)*(2-A*w)/(2*(1-A*w+B*w**2))
    # Coefficients c_j = -j [X^j] log Q / 4 by Q'=Q(log Q)'.
    C=[{0:F(1)}]
    for j in range(1,33):
        a={i:-F(j,4)*value for i,value in (q[j].items() if j<=4 else [])}
        for h in range(1,min(j,5)):
            for i,f in q[h].items():
                for m,c in C[j-h].items(): a[i+m]=a.get(i+m,0)-f*c
        C.append(a)
    # Check independently using the two exact conjugate pairs of zeros.
    for j in range(11):
        A1=(1-float(y))*(1+1/np.sqrt(2))/2
        A2=(1-float(y))*(1-1/np.sqrt(2))/2
        rhs=sum(np.cos(j*np.arccos(2*t-1)) for t in (A1,A2))/2
        assert abs(float(v(C[j]))-rhs)<2e-13
    return C, y

def L(poly):
    # L(s^i) = i^2 s^i - i(i-1/2) s^(i-1)
    a=[F(0)]*len(poly)
    for i,c in enumerate(poly):
        a[i]+=i*i*c
        if i:a[i-1]-=i*(i-F(1,2))*c
    return a

def cheb(poly):
    # s^i = 2^(-2i) [binom(2i,i) + 2 sum_{j=1}^i binom(2i,i-j) cos(j theta)].
    return [sum((1 if j==0 else 2)*F(comb(2*i,i-j),4**i)*poly[i]
                for i in range(j,len(poly))) for j in range(len(poly))]

def test_smoothing(C,y):
    verified = 0
    for a in range(5):
        d=[sum(c*(-4*m)**a*y**m for m,c in t.items()) for t in C]
        # For tests of degree <=32 it suffices to match the first 32 Fourier modes.
        # The proof, not this truncation, justifies positivity of the infinite series.
        scale=1+4*sum(abs(q) for q in d[1:])
        B=lambda t: int(a==0)+scale*t**(a+1)
        moments=[F(1)]+[d[j]/B(j*j) for j in range(1,len(d))]
        assert 2*sum(abs(u) for u in moments[1:])<F(1,2)
        for i in range(len(d)):
            test=[F(0)]*i+[F(1)]
            zz=test
            for r in range(a+1):zz=L(zz)
            conj=[scale*v+int(a==0)*t for v,t in zip(zz,test)]
            assert sum(x*y1 for x,y1 in zip(cheb(test),d))==sum(x*y1 for x,y1 in zip(cheb(conj),moments))
            verified+=1
    return verified

def check_order_bound():
    cnt=0
    for dims in range(2,8):
        for b in range(10):
            for N in range(b,24):
                num=comb(N+dims,dims)-comb(N-b+dims,dims)
                assert num == sum(comb(s+dims-1,dims-1) for s in range(N-b+1,N+1))
                assert num<=b*comb(N+dims-1,dims-1)
                cnt+=1
    return cnt

if __name__=='__main__':
    result={'torus':verify_torus(),'ring_magnetization':'exact rational identity at y=3/7, X=2/9',
            'finite_moment_identities':test_smoothing(*verify_ring()),
            'jet_counts':check_order_bound(),'scope':'finite algebra and normalization checks only'}
    print(json.dumps(result,indent=2))
