"""Small product cuts and the coefficient substitution. Standard library only."""
from math import isqrt,comb
from fractions import Fraction as F
def ceilroot(n):
    return isqrt(n-1)+1
def check_trees():
    # Four sets of factor subtrees on four vertices with path or branching.
    for x in [[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)]]:
        for y in [[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)]]:
            e=[(4*i+k,4*j+k) for i,j in x for k in range(4)]+[(4*k+i,4*k+j) for i,j in y for k in range(4)]
            peak=[0]*17
            for mask in range(1,1<<16):
                k=mask.bit_count()
                z=sum((mask>>i)&(mask>>j)&1 for i,j in e)
                peak[k]=max(peak[k],z)
                assert 4*k-2*z>=2*ceilroot(4*k)
            # If every factor is a path, all sharp rectangles fit.
            if x[-1][0]==2 and y[-1][0]==2:
                assert peak[1:]==[2*k-ceilroot(4*k) for k in range(1,17)]
    print('262140 nonempty product subsets, four tree pairs and 16 sharp path-product optima')
def series():
    # Compute z=x(1+z)^2/4 and (1-x)^(-1/2) by triangular operations.
    N=28
    z=[F(0)]*(N+1)
    a=[F(1)]
    for n in range(1,N+1):
        z[n]=(int(n==1)+2*z[n-1]+sum(z[i]*z[n-1-i] for i in range(n)))/4
        a.append(a[-1]*F(2*n-1,2*n))
    for k in range(N+1):
        for n in range(N+1):
            assert a[n]==(F(comb(2*n,n-k),4**n) if n>=k else 0)
        a=[sum(z[j]*a[i-j] for j in range(i+1)) for i in range(N+1)]
    print('841 rational coefficient identities through order 28')
if __name__=='__main__':
    check_trees();series()
