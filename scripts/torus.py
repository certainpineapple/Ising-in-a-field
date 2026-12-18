"""Exact finite checks for the square-torus manuscript. Python 3.10+, stdlib.

Write u = beta*h.  An edge has weight 12 for equal spins and 5 otherwise,
up to an overall constant.  These weights correspond to exp(2*beta)=12/5.
If H is the histogram, f(u) = sum_k H[k] exp((n*n-2*k)*u) / sum_k H[k].
The manuscript uses z with u=beta*m**(15/8)*z.  We remove this common
field factor and work in u.  The unscaled pressure uses 1/n**2.  After
rescaling it uses 1/(n*m)**2.  The doubling inequality is homogeneous.
No finite test proves any infinite-volume assertion.
"""
from fractions import Fraction as F
from math import factorial

ORDER = 12


def direct(n):
    """Count each horizontal and vertical bond once, including the seams."""
    sites = n*n
    edges = []
    for i in range(sites):
        row, col = divmod(i, n)
        edges.extend(((i, row*n+(col+1) % n), (i, (i+n) % sites)))
    weights = [12**(len(edges)-d)*5**d for d in range(len(edges)+1)]
    counts = [0]*(sites+1)
    for word in range(1 << sites):
        d = sum(((word >> i) ^ (word >> j)) & 1 for i, j in edges)
        counts[word.bit_count()] += weights[d]
    return counts


def rows(n):
    """Propagate the last row and total number of minus spins, then close."""
    states = range(1 << n)
    def weight(d):
        return 12**(n-d)*5**d
    vertical = [[weight((i ^ j).bit_count()) for j in states] for i in states]
    horizontal = [vertical[r][(r >> 1) | ((r & 1) << (n-1))] for r in states]
    counts = [0]*(n*n+1)
    for first in states:
        table = {(first, first.bit_count()): horizontal[first]}
        for _ in range(1, n):
            new = {}
            for (prev, k), val in table.items():
                for r in states:
                    key = (r, k+r.bit_count())
                    new[key] = new.get(key, 0) + val*horizontal[r]*vertical[prev][r]
            table = new
        for (last, k), val in table.items():
            counts[k] += val*vertical[last][first]
    return counts


def coefficients(hist):
    sites = len(hist)-1
    return [F(sum(h*(sites-2*k)**(2*j) for k, h in enumerate(hist)),
              sum(hist)*factorial(2*j)) for j in range(ORDER+1)]


def sums(a):
    """Use s f'(s)/f(s) in the variable s=u^2 to obtain zero power sums."""
    b = [F(0)]
    for j in range(1, ORDER+1):
        b.append(j*a[j] - sum(b[k]*a[j-k] for k in range(1, j)))
    return [(-1)**(j+1)*bj for j, bj in enumerate(b)]


def pressure(a, sites):
    """Independently expand log(1+w)/sites as a polynomial in u^2."""
    w = [F(0)] + a[1:]
    power = [F(1)] + [F(0)]*ORDER
    log = [F(0)]*(ORDER+1)
    for k in range(1, ORDER+1):
        power = [sum(power[j-i]*w[i] for i in range(j+1))
                 for j in range(ORDER+1)]
        for j in range(k, ORDER+1):
            log[j] += F((-1)**(k+1), k*sites)*power[j]
    return [(-1)**(j+1)*j*c for j, c in enumerate(log)]


def bracket(hist):
    """Bracket y=1-cos(theta), theta=beta*t, by rational bisection."""
    sites = len(hist)-1
    def value(y):
        c = 1-y
        cheb = [F(1), c]
        for _ in range(2, sites+1):
            cheb.append(2*c*cheb[-1]-cheb[-2])
        return sum(h*cheb[abs(sites-2*k)] for k, h in enumerate(hist))

    lo, hi = F(0), F(4, sites**2)
    # 2*y <= theta^2 <= 4*y/(2-y), by sin(x) <= x <= tan(x) at x=theta/2.
    # Thus sites*theta < 3 < pi and the cosine sum is strictly decreasing.
    assert sites**2*4*hi/(2-hi) < 9
    assert value(lo) > 0 > value(hi)
    for _ in range(24):
        mid = (lo+hi)/2
        if value(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert lo > 0 and value(lo) > 0 >= value(hi)
    return lo, hi


def check(n):
    sites = n*n
    hist, rec = direct(n), rows(n)
    assert hist == rec == hist[::-1]
    assert hist[0] == 12**(2*sites)
    p = sums(coefficients(hist))
    q = pressure(coefficients(rec), sites)
    assert all(sites*q[j] == p[j] > 0 for j in range(1, ORDER+1))
    assert all(q[j]**2 <= q[j-1]*q[j+1] for j in range(2, ORDER))
    assert all(q[2*j] <= sites*q[j]**2 for j in range(1, ORDER//2+1))
    lo, hi = bracket(hist)
    # Bounds on the largest inverse squared zero X in u. Check necessary
    # consequences of X^j <= p[j] <= X^(j-1) p[1] at both bracket ends.
    xlo, xhi = (2-hi)/(4*hi), 1/(2*lo)
    assert all(xlo**j <= p[j] <= xhi**(j-1)*p[1] for j in range(1, ORDER+1))
    print(f"{n}x{n}: {1 << sites} states, histogram and cyclic row recursion agree")
    print(f"  {lo} < 1-cos(beta*t_first) <= {hi}")
    print(f"  orders 1..{ORDER}: normalization, positivity, log convexity,")
    print(f"  doubling through 2j={ORDER} and first-zero consistency passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the exact checks are enabled.")
    e = F(17, 16)**16 * F(2, 255)
    assert e < F(1, 33) and (1+e)/(1-e) < F(17, 16)
    print("Shell induction constants passed; exp(2 beta) = 12/5 for both tori.")
    for n in (3, 4):
        check(n)
