"""Legendre / arcsine mixture tests and bivariate bounds for the angular density."""

from fractions import Fraction as F
from math import comb, lcm
from polynomials import series_table


def halve(a):
    # Both outputs scaled up by 2^degree.
    d = len(a) - 1
    l = []
    r = []
    for k in range(d + 1):
        l.append(a[0] << (d - k))
        r.append(a[-1] << (d - k))
        a = [s + t for s, t in zip(a, a[1:])]
    return l, r[::-1]


def bound(a, depth=6):
    s = min(a)
    if depth == 0 or min(a[0], a[-1]) == s:
        return s
    return F(min(bound(row, depth - 1) for row in halve(a)), 2 ** (len(a) - 1))


def low_bound(n=46, depth=2, table=None, limit=16):
    # Bernstein on Y in [0,1/16], c in [-1,1].  Divide by q^4=Y^2.
    raw = (series_table() if table is None else table)[1 : n + 1]
    if n < 1 or len(raw) != n or limit <= 0 or depth < 0:
        raise ValueError("invalid data or parameters")
    e = 2 * n - 2
    f = n - 1
    Z = limit**e
    den = lcm(*(comb(e, k) for k in range(e + 1)))
    den2 = lcm(*(comb(f, k) for k in range(f + 1)))
    Y = []
    C = []
    for j, a in enumerate(raw, 1):
        if any(a[:2]) or len(a) > 2 * j + 1:
            raise ValueError("degree")
        v = [y * (den // comb(e, k)) * limit ** (e - k) for k, y in enumerate(a[2:])]
        Y.append(
            [
                sum(z * comb(h, k) for k, z in enumerate(v[: h + 1]))
                for h in range(e + 1)
            ]
        )
        # U_(j-1)(2t-1) from the imaginary part of (sqrt(t)+i sqrt(1-t))^(2j).
        C.append(
            [
                j
                * (den2 // comb(f, h))
                * sum(
                    (-1) ** (j - 1 - k) * comb(2 * j, 2 * k + 1) * comb(n - j, h - k)
                    for k in range(max(0, h - (n - j)), min(j - 1, h) + 1)
                )
                for h in range(f + 1)
            ]
        )
    y = list(zip(*Y))
    c = list(zip(*C))
    rows = [[sum(r * s for r, s in zip(w, v)) for v in c] for w in y]
    z = min(bound(row, depth) for row in rows)
    return F(z, 2 * den2 * den * Z)
