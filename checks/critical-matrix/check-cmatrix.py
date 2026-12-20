"""Independent finite-period check of the critical transfer projector."""
import numpy as np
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
 pred=np.array([-n*(K+np.log(np.cosh(K)))+sum(np.arcsinh(np.sin(grid/2))) for grid in (2*np.arange(n)*np.pi/n,theta)])
 assert max(err,cerr,*abs(pred-np.log(ev))) < 1.e-11
 print(n,err,cerr,n*(np.log(ev[1])-n*g),n*np.log(ev[1]/ev[0]))
print('predicted limits',np.pi/12,np.pi/4)
