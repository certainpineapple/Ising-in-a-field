"""Reproduce independent layer checks; uses numpy and mpmath."""
import itertools, numpy as np, mpmath as mp
K=np.arcsinh(1)/2
s,c=np.sinh(K),np.cosh(K)
def stripcheck(k):
    # construct H directly on spin configurations
    arr=np.array(list(itertools.product([-1,1],repeat=k)))
    v=K/2*(arr[:,1:]*arr[:,:-1]).sum(axis=1)
    H=np.exp(v[:,None]+v[None,:]+K*(arr@arr.T))
    l,V=np.linalg.eigh(H)
    x=arr*V[:,-1,None]
    # Jacobi matrix and creation factors
    C=np.diag([np.sqrt(2)]+[2.]*(k-1))
    low=np.diag([-s]+[-.5]*(k-2),1);C+=low+low.T
    lam,A=np.linalg.eigh(C);gam=np.arccosh(lam)
    Q0=np.ones(k);Q1=2*(2-lam);Q=[Q0,Q1]
    while len(Q)<k: Q.append(2*(2-lam)*Q[-1]-Q[-2])
    B=-np.sinh(gam)*A[0,:]/c*np.array(Q)
    def elem(q):
        return A[q//2] if q%2==0 else B[q//2]
    def pair(q,r):
        return (-1)**(q%2)*np.dot(elem(q),elem(r))
    def wick(sequence,indices):
        if len(sequence)==len(indices):
            return np.linalg.det(np.array([elem(x)[list(indices)] for x in sequence]))
        z,*rest=sequence
        # sum over disjoint pairs without overcounting, fixing first index choice
        def recur(todo,free):
            if len(todo)+len(free)==len(indices):
                return np.linalg.det(np.array([elem(x)[list(indices)] for x in free+todo]))
            if not todo:return 0.
            f=todo[0]
            res=0.
            if len(free)<len(indices): res+=recur(todo[1:], free+[f])
            for j in range(1,len(todo)):
                res+=(-1)**(j-1)*pair(f,todo[j])*recur(todo[1:j]+todo[j+1:],free)
            return res
        return recur(sequence,[])
    v=np.zeros((3,3,5))
    for n in [1,3,5]:
        for I in itertools.combinations(range(k),n):
            g=np.sum(gam[list(I)])
            F=np.array([(-1)**j*wick(list(range(2*j+1)),I) if n<=2*j+1 else 0 for j in range(3)])
            v+=np.outer(F,F)[:,:,None]*np.exp(-g*np.arange(5))
    err=0
    for r in range(5):
        exact=x[:,:3].T@np.linalg.matrix_power(H/l[-1],r)@x[:,:3]
        err=max(err,np.max(abs(exact-v[:,:,r])))
    return err
for k in [4,5,6,7,8]:
    err=stripcheck(k);print("width",k,"max error",err)
    assert err<1e-10

mp.mp.dps=100
t=mp.sqrt(2)-1;a=t*t;s=mp.sqrt(t/2);c=1/(2*s);C0=1/(t*mp.pi)
C=mp.pi**mp.mpf('.75')*2**mp.mpf('-.375')*mp.barnesg(.5)*(1-a)**mp.mpf('.375')*(1+a)**mp.mpf('.125')
print('asymptotic constant',mp.nstr(C,16))
def mom(k):
    return C0/c*mp.fsum(mp.binomial(k,j)*(-1)**(k-j)*4**j*4*mp.betainc(mp.mpf('1.5')+j,.5,0,.5) for j in range(k+1))
moments=[mom(i) for i in range(61)]
for n in [1,2,3,4,5,10,20,30]:
    b=2**(n*n)/(2*s)**n*mp.det(mp.matrix([[moments[i+j]-moments[i+j+1] for i in range(n)] for j in range(n)]))
    print(n,mp.nstr(b,16),mp.nstr(b/n**.375,12))
