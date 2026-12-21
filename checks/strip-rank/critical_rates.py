"""Integer certificates for the critical, isotropic strip. Run with Python and NumPy.
There is no floating-point root isolation or tolerance-based rank test.
"""
from math import factorial
import numpy as np

D = 10**17
DEPTH = 88
TAYLOR = 32
def sign(a, b):
    """Sign of a + b sqrt(2)."""
    if b < 0:
        return -sign(-a, -b)
    if b == 0:
        return (a > 0) - (a < 0)
    if a >= 0:
        return 1
    return 1 if a*a < 2*b*b else -1

def at(k, x, scale):
    # scale^i U_i(x/scale); keep the last three values.
    a, b = 1, 2*x
    for _ in range(2, k+1):
        c = 2*x*b - scale**2*a
        if _ == k:
            return sign(c-4*scale*b+3*scale**2*a, 2*scale*(b-scale*a))
        a, b = b, c

def isolate(k):
    s = 4*k*k
    roots = []
    p = at(k, -s, s)
    for n in range(-s+1, s+1):
        r = at(k, n, s)
        assert r*p != 0
        if r != p:
            l, d = n-1, s
            for _ in range(DEPTH):
                l, d = 2*l, 2*d
                m = at(k, l+1, d)
                assert m
                l += int(m == p)
            roots.append((l,d))
        p = r
    assert len(roots) == k
    return roots

# For 0 <= v <= 2, use the terms through v^64/64!, followed
# by at most twice the next term. All bounds share a denominator.
DEN = factorial(2*TAYLOR+2)*D**(2*TAYLOR+2)
COEF = [DEN//(factorial(2*i)*D**(2*i)) for i in range(TAYLOR+1)]
def bounds(n):
    assert 0 <= n <= 2*D
    y = COEF[-1]
    v = n*n
    for a in reversed(COEF[:-1]):
        y = v*y+a
    return y,y+2*v**(TAYLOR+1)

def rate(l,d):
    # x in (l/d,(l+1)/d), lambda=2-x, gamma=arcosh(lambda).
    low, high = 0, 2*D
    def side(n):
        a,b = bounds(n)
        if b*d < (2*d-l-1)*DEN:
            return -1
        if a*d > (2*d-l)*DEN:
            return 1
        return 0
    assert side(low)==-1 and side(high)==1
    while high-low>1:
        mid = (low+high)//2
        x = side(mid)
        assert x
        if x<0:
            low = mid
        else:
            high = mid
    return low

def sums(weights):
    a = np.array([0],dtype=np.int64)
    for x in weights:
        a = np.concatenate([a+i*x for i in range(-2,3)])
    return a

def verify(k):
    w = [rate(l,d) for l,d in isolate(k)]
    # Every rate is within 1/D of w_i/D. The two lists are symmetric.
    assert 2*sum(w) < 2**63-1
    a, b = sums(w[:k//2]), sums(w[k//2:])
    a.sort()
    assert np.count_nonzero(a==0)==np.count_nonzero(b==0)==1
    delta = 2**63-1
    for start in range(0,len(b),32768):
        block = b[start:start+32768]
        left = np.searchsorted(a, block, side='left')
        right = np.searchsorted(a, block, side='right')
        assert not np.any((right!=left) & (block!=0))
        lo, hi = left>0, right<len(a)
        for vals in [block[lo]-a[left[lo]-1], a[right[hi]]-block[hi]]:
            if len(vals):
                delta = min(delta, int(vals.min()))
    assert delta > 2*k
    return delta

if __name__ == '__main__':
    for k in range(2,19):
        print(k, verify(k), flush=True)
