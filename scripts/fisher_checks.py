"""Small square tori: exact spin counts, Fisher distances and winding terms.

NumPy proposes centres. All comparisons certifying the root counts, distances
and coefficients use integers and rational arithmetic. Run with assertions.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt
from pathlib import Path
import cmath
import json

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
CENTRE = 10**12
RADIUS = F(1, 10**9)
MARGIN = F(1, 10**8)


def histogram(n):
    """Index by minus-spin count and half the number of broken bonds."""
    size = n * n
    full = (1 << size) - 1
    ends = sum(1 << (n * j + n - 1) for j in range(n))
    hist = Counter()
    for a in range(1 << size):
        east = ((a & (full ^ ends)) << 1) | ((a & ends) >> (n - 1))
        south = ((a << n) & full) | (a >> (size - n))
        cuts = (a ^ east).bit_count() + (a ^ south).bit_count()
        assert cuts % 2 == 0
        hist[a.bit_count(), cuts // 2] += 1
    return hist


def by_rows(n):
    """Independent cyclic row transfer with the two exponents as labels."""
    states = range(1 << n)
    h = [(x ^ ((x >> 1) | ((x & 1) << (n - 1)))).bit_count() for x in states]
    hist = Counter()
    for first in states:
        old = {(first, first.bit_count(), h[first]): 1}
        for _ in range(1, n):
            new = defaultdict(int)
            for (last, k, d), w in old.items():
                for x in states:
                    new[x, k + x.bit_count(), d + h[x] + (x ^ last).bit_count()] += w
            old = new
        for (last, k, d), w in old.items():
            d += (first ^ last).bit_count()
            assert d % 2 == 0
            hist[k, d // 2] += w
    return hist


def low_orders(n):
    """Enumerate at most n minus sites, counting internal edges once."""
    neighbours = []
    for i in range(n * n):
        row, col = divmod(i, n)
        neighbours.append((row * n + (col + 1) % n, (i + n) % (n * n)))
    hist = Counter()
    for k in range(n + 1):
        for subset in combinations(range(n * n), k):
            occupied = set(subset)
            inside = sum(j in occupied for i in subset for j in neighbours[i])
            hist[k, 2 * k - inside] += 1
    return hist


def winding(n, hist, plane):
    """Compare m[q^m] log(Z_reduced) / n^2 as a polynomial in z=exp(-4K)."""
    size = n * n
    a = [[hist[j, e] for e in range(2 * j + 1)] for j in range(n + 1)]
    logs = [[0]]
    for j in range(1, n + 1):
        assert sum(a[j]) == comb(size, j)
        row = [j * v for v in a[j]]
        for k in range(1, j):
            for u, f in enumerate(logs[k]):
                for v, g in enumerate(a[j - k]):
                    row[u + v] -= f * g
        logs.append(row)
        expected = plane[j].copy()
        assert len(expected) == len(row)
        if j == n:
            # Two families of straight cycles. The plane table has no such term.
            for k in range(n + 1):
                expected[n + k] += 2 * (-1) ** k * comb(n, k)
        assert row == [size * t for t in expected], (n, j)
    print(f"side {n}: agreement below {n}, first difference 2*z^{n}*(1-z)^{n}")


def multiply(z, w):
    a, b = z
    c, d = w
    return (a * c - b * d, a * d + b * c)


def norm1(z):
    return abs(z[0]) + abs(z[1])


def lower(z):
    return max(abs(z[0]), abs(z[1]))


def distance(z, w):
    return lower((z[0] - w[0], z[1] - w[1]))


def centre(z):
    return tuple(F(round(CENTRE * t), CENTRE) for t in (z.real, z.imag))


def isolate(poly, c):
    """Rouche on the circle about c. Compute P(c+t) by Horner's rule."""
    coeff = [(poly[-1], 0)]
    for a in reversed(poly[:-1]):
        updated = [(a, 0)] + coeff
        for j, z in enumerate(coeff):
            u, v = multiply(c, z)
            x, y = updated[j]
            updated[j] = (x + u, y + v)
        coeff = updated
    tail = sum(norm1(z) * RADIUS**j for j, z in enumerate(coeff) if j != 1)
    assert tail < lower(coeff[1]) * RADIUS


def check_log(c, u):
    """Check that u is within MARGIN of the principal K-Kc for this root."""
    # e^(-4Kc) = 3-2 sqrt(2). Bound the Taylor remainder in the complex 1-norm.
    d = 10**24
    zc = 3 - 2 * F(isqrt(2 * d * d), d)
    a = (-4 * u[0], -4 * u[1])
    t = norm1(a)
    assert t <= 6
    m = 48
    term = (F(1), F(0))
    x, y = term
    for j in range(1, m + 1):
        p, q = multiply(term, a)
        term = p / j, q / j
        x += term[0]
        y += term[1]
    tail = t ** (m + 1) / factorial(m + 1) / (1 - t / (m + 2))
    error = (
        abs(zc * x - c[0])
        + abs(zc * y - c[1])
        + zc * tail
        + F(2, d) * (abs(x) + abs(y) + tail)
    )
    assert error < RADIUS
    # The whole disk is within 2*RADIUS of zc_exact*exp(-4u).
    # Use |log(1+w)| <= |w|/(1-|w|) and 3.14 < pi for branch selection.
    assert lower(c) > 3 * RADIUS
    rel = 2 * RADIUS / (lower(c) - RADIUS)
    assert rel / (4 * (1 - rel)) < MARGIN
    assert abs(u[1]) + MARGIN < F(314, 400)


def fisher(n, b, hist, expected):
    """Certify the number inside the radii L/10^6 and (L+1)/10^6."""
    deg = max(e for k, e in hist)
    poly = [0] * (deg + 1)
    for (k, e), count in hist.items():
        poly[e] += count * b ** (n * n - k)
    assert poly[0] > 0 and poly[-1] > 0
    centres = []
    inside = 0
    lo = F(expected, 10**6)
    hi = lo + F(1, 10**6)
    assert hi < F(314, 400)
    for z in np.polynomial.polynomial.polyroots(poly):
        c = centre(z)
        assert all(distance(c, v) > 2 * RADIUS for v in centres)
        centres.append(c)
        isolate(poly, c)
        u = centre(-cmath.log(z / (3 - 2 * 2**0.5)) / 4)
        check_log(c, u)
        d2 = u[0] ** 2 + u[1] ** 2
        assert d2 > (lo + MARGIN) ** 2
        if d2 < (hi - MARGIN) ** 2:
            inside += 1
        else:
            assert d2 > (hi + MARGIN) ** 2
    assert len(centres) == deg and inside == 2
    print(
        f"n={n} exp(-2H)=1/{b}  degree={deg}  {float(lo):.6f} < rho < {float(hi):.6f}  counts=0,2"
    )


def main():
    plane = json.loads((ROOT / "data/pressure46.json").read_text(encoding="utf8"))[
        "rows"
    ]
    for n, low in ((3, [287220, 366873]), (4, [213437, 329842])):
        hist = histogram(n)
        assert sum(hist.values()) == 2 ** (n * n)
        assert hist == by_rows(n)
        for b, value in enumerate(low, 1):
            fisher(n, b, hist, value)
        winding(n, hist, plane)
    for n in (5, 6):
        winding(n, low_orders(n), plane)


if __name__ == "__main__":
    main()
