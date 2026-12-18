"""Rational constants for the small and large contour comparison."""

from fractions import Fraction as F
from functools import lru_cache
from contour_area import lattice_counts

Q = F(7, 25)
SMALL = F(5, 16)
FULL = F(297, 1000)
DELTA = F(3, 50)
D = F(1, 15)
C = F(3, 250)
CUTOFF = 240


def tail(n, r):
    """At k>=n, bound sum c_k r^k times 1,k,k^2 by c_k<=4*3^(k-1)."""
    x = 3 * r
    p = F(4, 3) * x**n / (1 - x)
    m = x / (1 - x)
    return p, p * (n + m), p * (n * n + 2 * n * m + m + 2 * m * m)


@lru_cache(None)
def verify():
    q = Q
    t0 = F(35, 32)
    t = F(53, 50)
    # exp(a)<=1/(1-a)
    a = (1 + 2 * D) * DELTA / 4
    assert q * t0 / (1 - a) < SMALL
    assert q * t < FULL
    n = CUTOFF
    counts = dict(lattice_counts(n))
    assert [counts[j] for j in range(2, 12, 2)] == [0, 8, 24, 216, 1520]

    def moments(r):
        b0, b1, _ = tail(n + 1, r)
        return (
            (b0 + sum(c * r**k for k, c in counts.items())) / 2,
            (b1 + sum(k * c * r**k for k, c in counts.items())) / 32,
        )

    small = moments(SMALL)
    assert small[0] < t0 - 1 and small[1] < D / (1 + 2 * D)
    full = moments(FULL)
    assert full[0] < t - 1
    a0, a1, a2 = tail(n + 1, FULL)
    g = a0 / (2 * (n + 1))
    v = a1 / 32
    assert v < 1
    # For m>n/2 use m <= k/2 for all terms k>=2m.
    upper = a0 / 4 + a2 / (64 * (1 - v))
    best_m = None
    for m in range(n // 2, 1, -1):
        k = 2 * m
        y = counts[k] * FULL**k
        g += y / (2 * k)
        v += k * y / 32
        assert v < 1
        cost = m * (g + v / (1 - v))
        if cost > upper:
            upper = cost
            best_m = m
    assert g < C and v < F(7, 250)
    assert upper < F(9, 100) < 2 * (1 - 2 * D) * DELTA
    observations = (*small, full[0], g, v, upper)
    bounds = ("0.09209", "0.05756", "0.05993", "0.01101", "0.02753", "0.07863")
    for observed, limit in zip(observations, bounds):
        assert observed < F(limit), (float(observed), limit)
    return small, full, g, v, upper, best_m


def tails(q, order, j=0):
    """Uniform truncation for pressure correction (j=0), M (j=1), chi (j=2)."""
    from math import comb

    if order < 0 or j < 0:
        raise ValueError
    r = (F(q) / Q) ** 2
    if not (0 <= r < 1):
        raise ValueError("q must be smaller than 7/25")
    k = 4 * j
    start = order + 1
    # sum_{m>=start} m^k r^m
    L = [r**start / (1 - r)]
    for a in range(1, k + 1):
        L.append(
            (start**a * r**start + r * sum(comb(a, i) * L[i] for i in range(a)))
            / (1 - r)
        )
    return C * L[-1] / 4**j


if __name__ == "__main__":
    a, b, g, v, mw, i = verify()
    print("small", *map(float, a), "full", *map(float, b))
    print(
        "log norm, filled area, comparison, worst m", float(g), float(v), float(mw), i
    )
    for q in (F(1, 10), F(1, 5), F(1, 4)):
        for order in (12, 24, 48, 96, 192):
            print(q, order, *["%.4g" % float(tails(q, order, j)) for j in range(3)])
