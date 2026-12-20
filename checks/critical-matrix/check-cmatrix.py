"""Independent finite-period check of the critical transfer projector."""
import numpy as np

def cut_signs(n, chosen):
    left=[j for j in range(n) if j in chosen]
    right=[j for j in range(n) if j not in chosen]
    a=np.arange(1<<len(left))[:,None]
    b=np.arange(1<<len(right))[None,:]
    rows=[sum(1<<k for k,j in enumerate(right) if j<i) for i in left]
    space={0}
    for row in rows: space |= {x^row for x in space}
    inv=sum(((a>>i)&1)*((b>>j)&1) for i,row in enumerate(rows)
            for j in range(len(right)) if row&(1<<j))
    signs=1-2*(np.broadcast_to(inv,(a.size,b.size))%2)
    words=(sum(((a>>i)&1)<<j for i,j in enumerate(left))+
           sum(((b>>i)&1)<<j for i,j in enumerate(right)))
    return signs,words,len(space)

def check_all_cuts():
    count=0
    for n in range(2,9):
        for mask in range(1,(1<<n)-1):
            I={i for i in range(n) if (mask>>i)&1}
            m=sum((i-1)%n not in I for i in I)
            signs,words,r=cut_signs(n,I)
            # An independent stable sort of occupied positions gives the permutation sign.
            expected=[]
            for word in range(1<<n):
                occ=[j for j in range(n) if (word>>j)&1]
                order=sorted(occ,key=lambda j:j not in I)
                n_inv=sum(x>y for i,x in enumerate(order) for y in order[i+1:])
                expected.append((-1)**n_inv)
            assert np.array_equal(signs,np.array(expected)[words])
            assert np.linalg.matrix_rank(signs)==r<=2**m
            if n==4 and I=={0,3}:
                assert (expected[3],expected[10])==(1,-1)
            count+=1
    print('cyclic partitions verified',count)

check_all_cuts()

nodes,weights=np.polynomial.legendre.leggauss(64)
K=np.arcsinh(1)/2
q=np.exp(-2*K)
g=-K-np.log(np.cosh(K))+np.dot(weights,np.arcsinh(np.sin(np.pi*(nodes+1)/2)))/2
for n in (4,6,8,10):
 L=2**n; words=np.arange(L); bits=np.array([[1-2*((w>>j)&1) for w in words] for j in range(n)])
 side=np.exp(K*bits.sum(axis=0)/2)
 T=np.diag(side)
 for j in range(n):
  mask=(1<<j)|(1<<((j+1)%n))
  T+=q*T[words^mask]
 T*=side[:,None]*np.exp(-K*n)
 ev,w=np.linalg.eigh(T);ev=ev[-2:]
 v=w[:,-1]
 C=np.empty((n,n))
 for i in range(n):
  a=words^(1<<i)
  for j in range(n):
   b=words^(1<<j)
   C[i,j]=np.dot(v[a]*np.prod(bits[:i],axis=0),v[b]*np.prod(bits[:j+1,b],axis=0))
 theta=(2*np.arange(n)+1)*np.pi/n
 u=(np.sqrt(2)*np.sin(theta/2)+1j*np.cos(theta/2))/np.sqrt(1+np.sin(theta/2)**2)
 F=np.exp(1j*np.outer(np.arange(n),theta))/np.sqrt(n)
 O=(F*u)@F.conj().T
 err=np.max(np.abs(C-O))
 A=v.reshape((2**(n//2),-1))
 p=np.linalg.svd(A,compute_uv=False)**2
 nu=np.linalg.svd(O[:n//2,:n//2],compute_uv=False)
 pp=np.array([1.])
 for x in nu:pp=np.kron(pp,[(1-x)/2,(1+x)/2])
 cerr=np.max(np.abs(np.sort(p)-np.sort(pp)))
 # Include origins that split a cyclic arc. Compare the entire Schmidt spectrum.
 for m in range(1,n//2+1):
  if n%(2*m):continue
  size=n//(2*m)
  base=None
  for start in range(n):
   I={i for i in range(n) if ((i-start)%n)//size%2==0}
   signs,idx,r=cut_signs(n,I)
   assert r<=2**m
   eig=np.sort(np.linalg.svd(signs*v[idx],compute_uv=False)**2)
   sub=O[np.ix_(sorted(I),sorted(I))]
   probs=np.array([1.])
   for x in np.linalg.svd(sub,compute_uv=False):
    probs=np.kron(probs,[(1-x)/2,(1+x)/2])
   if base is None:base=eig
   assert max(abs(eig-np.sort(probs)))<1.e-11
   assert max(abs(eig-base))<1.e-11
 pred=np.array([-n*(K+np.log(np.cosh(K)))+sum(np.arcsinh(np.sin(grid/2))) for grid in (2*np.arange(n)*np.pi/n,theta)])
 assert max(err,cerr,*abs(pred-np.log(ev))) < 1.e-11
 print(n,err,cerr,n*(np.log(ev[1])-n*g),n*np.log(ev[1]/ev[0]))
print('predicted limits',np.pi/12,np.pi/4)
