"""Finite-field transfer checks; only a nonzero minor certifies a real lower bound."""
import numpy as np
P=1000003
def rank(a):
    a=a.copy()%P
    j=0
    for col in range(a.shape[1]):
        q=np.flatnonzero(a[j:,col])
        if not len(q):continue
        a[[j,j+q[0]]]=a[[j+q[0],j]]
        p=pow(int(a[j,col]),-1,P)
        a[j]=a[j]*p%P
        a[j+1:]=(a[j+1:]-a[j+1:,col,None]*a[j])%P
        j+=1
    return j

def compute(k,L,delta,rect=None,uniform=False):
    # k rows; L left cols, final transfer to seam.
    x=np.arange(1<<k,dtype=np.int64)
    z=1-2*((x[:,None]>>np.arange(k))&1)
    def t(c,i,vertical):
        return (1 if uniform else 1+(9*i+3*c+7*vertical)%10)*pow(19,-1,P)%P
    def V(c):
        v=np.ones(len(x),np.int64)
        for i in range(k-1):
            v=v*(1+t(c,i,1)*z[:,i]*z[:,i+1])%P
        return v[:,None]
    def D(c,a):
        for i in range(k):
            r=t(c,i,0)
            a=((1+r)*a+(1-r)*a[x^(1<<i)])%P
        return a
    A=np.ones((len(x),1),np.int64)
    for c in range(L):
        if c:A=D(c-1,A)
        A=A*V(c)%P
        if rect:
            top,h,w=rect
            if c>=L-w:
                lab=(x>>top)&((1<<h)-1)
                A=(A[:,:,None]*(lab[:,None,None]==np.arange(1<<h)[None,None,:])).reshape(len(x),-1)
        else:
            A=np.concatenate((A,A[:,0,None]*z%P),axis=1)
    if not rect:A=A[:,1:]
    if delta:
        A=D(L-1,A)
        B=V(L)*A%P
    else:B=D(L-1,A)
    G=A.T@B%P
    assert np.all(G==G.T)
    r=rank(G)
    print("ranks",k,L,delta,rect,uniform,r)
    return r
if __name__=="__main__":
    for k in range(2,10):
        L=(k+1)//2
        for delta in (0,1):
            for u in (0,1):
                assert compute(k,L,delta,uniform=u)==k+(L-1)*(k-2)
    for delta in (0,1):
        assert compute(12,6,delta,(2,2,2))==16
        # Additional cases outside the stated sufficient margins
        for u in (0,1):
            assert compute(10,5,delta,(3,3,3),uniform=u)==256
