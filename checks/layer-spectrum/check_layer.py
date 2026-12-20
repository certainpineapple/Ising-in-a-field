"""Small independent checks of layer spectrum constants and polar end state."""
import mpmath as mp
import numpy as np
mp.mp.dps = 100
K = mp.log(1 + mp.sqrt(2)) / 2
c, s = mp.cosh(K), mp.sinh(K)
a = (mp.sqrt(2) - 1) ** 2
C0 = (1 + mp.sqrt(2)) / mp.pi
Cstar = mp.pi ** mp.mpf('.75') * 2 ** mp.mpf('-.375') * mp.barnesg(mp.mpf('.5')) * (1-a) ** mp.mpf('.375') * (1+a) ** mp.mpf('.125')
print("Cstar", mp.nstr(Cstar, 18))
def moment(j):
    b = mp.mpf('1.5') + j
    return 4*C0/(c*mp.sqrt(2)) * mp.beta(b,2) * mp.hyp2f1(.5,b,b+2,.5)

data = [moment(j) for j in range(81)]
for n in [1,2,4,8,16,24,40]:
    H = mp.matrix([[data[i+j] for j in range(n)] for i in range(n)])
    b = 2 ** (n*n+n*(n-1)) * mp.det(H)/(2*s)**n
    print("depth", n+1, "b", mp.nstr(b,14), "ratio", mp.nstr(b/(Cstar * n**mp.mpf('.375')),14))

for k in [2,4,6,10,20,50]:
    Kf=float(K)
    J=np.eye(k)[::-1]
    E=np.diag([1]+[np.sqrt(2)]*(k-1))
    P=np.eye(k,k,-1)
    D=np.block([[np.cosh(Kf)*np.eye(k),np.sinh(Kf)*np.eye(k)],
                [np.sinh(Kf)*np.eye(k),np.cosh(Kf)*np.eye(k)]])
    S=D@np.block([[E,-P],[-P.T,J@E@J]])@D
    Cs=S[:k,:k]
    B=S[:k,k:]@J
    A=Cs-B
    lam,Q=np.linalg.eigh(A)
    plus=Q[:,lam>1]
    minus=Q[:,lam<1]
    W=np.linalg.eigh(J)[1][:,:k//2]
    Z=(minus.T @ W) @ np.linalg.inv(plus.T @ W)
    sigma=np.linalg.norm(Z,2)
    assert sigma<=1 and len(plus.T)==len(minus.T)==k//2
    assert np.linalg.eigvalsh(B@J+J@B).min()>0
    assert np.linalg.norm((Cs+B)@A-np.eye(k))<1e-11
    print("strip",k,"Z0_max",sigma)
