"""Check geometric input only. No Ising magnetization or correlation is simulated."""
from fractions import Fraction as Q
from math import log
from itertools import product


def height(k, a, b, D):
    # Linear interpolation of the unrounded height between two adjacent knots.
    assert 0 < a < b <= 1 and D*a > b
    u, v = Q(1)/b, Q(1)/a
    left = 1
    while left*D <= k:
        u, v = v, u
        left *= D
    x = u*left + (k-left)*(D*v-u)/(D-1)
    return -(-x.numerator // x.denominator)


def verify(a, b, D, kmax, display=False):
    smin = (D/b-1/a)/(D-1)
    smax = (D/a-1/b)/(D-1)
    extras = 0
    prev = None
    hist = [1]
    for k in range(1,kmax+1):
        e = height(k,a,b,D)
        assert k/b <= e < k/a+1
        if prev is not None:
            assert smin-1 < e-prev < smax+1
        prev = e
        N = 1 << k
        new = k*(1<<e)
        left = N-1+extras
        extras += new-1
        # S_N = log base 9 of L_N, stored without constructing the lattice.
        S = N+extras
        hist.append(S)
        assert S >= new and S == left+new
        if k>10 and smin>=1:
            # At the start of a dyadic band n=2^k, check an explicit
            # sufficient inequality for the additional field hypothesis.
            assert 4*hist[k-8] < left-8
        if k & (k-1) == 0 and display:
            # log log (L_N/20) computed via log(S), with no huge floats.
            ll = log(S)+log(log(9)-log(20)*float(Q(1,S)))
            print(f"k={k:4d}  k/e_k={k/e:.6f}  log(N)/log(log(L_N/20))={log(N)/ll:.6f}")
    print('geometry checks passed',a,b,D,kmax)


def lattice_check():
    V=L=1
    points={(0,0)}
    E=0
    for b in [3,4,3,5]:
        offspring=4*(b-1)
        points={(i*L+x,j*L+y) for i,j in product(range(b),repeat=2)
                if i in (0,b-1) or j in (0,b-1) for x,y in points}
        E=offspring*(E+L)
        V*=offspring
        L*=b
        assert len(points)==V
        assert sum(int((x+1,y) in points)+int((x,y+1) in points)
                   for x,y in points)==E
    print('exact seam edge counts passed for ratios 3,4,3,5')


if __name__=="__main__":
    assert Q(4,3)**5 > 4 and Q(4,3)**2 < 2
    lattice_check()
    verify(Q(2,5),Q(1,2),2,4096,True)
    verify(Q(1,5),Q(1),7,1000)
    verify(Q(3,7),Q(4,9),2,1000)
    verify(Q(1,5),Q(7,10),4,1000)
