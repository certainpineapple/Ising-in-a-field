"""Exact modular minors for the Ising separator rank problem. Python 3.10+, NumPy."""
import math
import numpy as np

P=65537
assert all(P % k for k in range(2,math.isqrt(P)+1))
s2=next(j for j in range(P) if j*j%P==2)
SQ=s2-1
Ts={'1/2':pow(2,-1,P),'sqrt(2)-1':SQ}
assert (SQ**2+2*SQ-1)%P==0

def rank(M):
    A=M.copy()%P
    r=0
    piv=[]
    for k in range(A.shape[1]):
        ids=np.flatnonzero(A[r:,k])
        if not len(ids): continue
        i=r+ids[0]
        A[[i,r]]=A[[r,i]]
        A[r,k:]=(A[r,k:]*pow(int(A[r,k]),-1,P))%P
        A[r+1:,k:] = (A[r+1:,k:]-A[r+1:,k,None]*A[r,k:])%P
        piv.append(k)
        r+=1
        if r==len(A):break
    return r,piv

def transfer(k,L,t,w):
    # Work in the Walsh basis, even and odd sectors indexed separately.
    H=np.array([pow(t,u.bit_count(),P) for u in range(1<<k)],dtype=np.int64)
    even=np.array([u for u in range(1<<k) if not u.bit_count()%2])
    odd=even^1
    io=np.zeros(1<<k,dtype=int)
    io[even]=io[odd]=np.arange(len(odd))
    X=[io[odd^(1<<j)] for j in range(k)]
    sw=[None]+[io[even^(3<<(i-1))] for i in range(1,k)]
    # state at each allowed site in a field-free strip starting at its free end
    state=np.zeros(len(even),dtype=np.int64);state[0]=1
    src=[]
    for _ in range(L):
        state=H[even]*state%P
        for g in range(1,k): state=(state+w*state[sw[g]])%P
        src.append(state[X].T)
    # backward contraction of the suffix in the odd sector, including the step to S
    suffix=np.diag(H[odd])
    out=np.empty((k,len(odd),L),dtype=np.int64)
    for i in range(L-1,-1,-1):
        out[:,:,i]=((suffix@src[i])%P).T
        for g in range(1,k): suffix=(suffix+w*suffix[:,sw[g]])%P
        suffix=(suffix*H[odd])%P
    return out,odd


def sectors(k,j):
    r = 2*j-1
    m,p = k//2,(k+1)//2
    return {(a,b) for a in range(p+1) for b in range(m+1)
            if a+b<=r and (a+b)%2 and r+a-b<=2*p and r-a+b<=2*m}

def size(k,s):
    return sum(math.comb((k+1)//2,a)*math.comb(k//2,b) for a,b in s)

def check(k,t,w):
    L = 1<<k
    out,_ = transfer(k,L,t,w)
    # Use pivot columns alone for unions.
    sets = [sectors(k,j) for j in range(1,(k+1)//2+1)]
    rows, bases = [],[]
    for i,s in enumerate(sets):
        dim,cols = rank(out[i])
        assert dim==size(k,s),(k,i,dim,size(k,s))
        rows.append(dim)
        bases.append(out[i][:,cols])
    masks = range(1,1<<len(sets)) if k<=7 else [2**i-1 for i in range(2,len(sets)+1)]
    for mask in masks:
        take=[i for i in range(len(sets)) if mask & (1<<i)]
        if len(take)<2:
            continue
        target=size(k,set().union(*(sets[i] for i in take)))
        assert rank(np.hstack([bases[i] for i in take]))[0]==target
    return rows

if __name__=='__main__':
    for k in range(2,10):
        data=[]
        for t,w in [(SQ,SQ),(Ts['1/2'],Ts['1/2']),(Ts['1/2'],pow(3,-1,P))]:
            data.append(check(k,t,w))
        assert data[0]==data[1]==data[2]
        print(k,data[0],flush=True)
