"""Legendre / arcsine mixture tests and bivariate bounds for the angular density."""

from fractions import Fraction as F
from math import comb, lcm
from matching_moments import nonpositive_pivot, moments
from pressure_inverse import series_table


def negative(q=F(9, 10), n=10, table=None):
    d = [a * F(4**j, comb(2 * j, j)) for j, a in enumerate(moments(q, n, table))]
    b = lcm(*(r.denominator for r in d))
    r = [int(a * b) for a in d]
    h = n // 2 + 1
    out = nonpositive_pivot([r[i : i + h] for i in range(h)])
    if out is None:
        return None
    k, v = out
    return k + 1, F(v, b ** (k + 1))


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


def recover(B):
    # [4C]^j = alpha^j [s^j] B(s,v)^(2j). Invert cosine transform.
    from pressure_inverse import times, add, divide

    a = [[0]]
    R = [[1]] + [[0]] * (len(B) - 1)
    for j in range(1, len(B)):
        for rep in (1, 2):
            for r in range(len(B) - 1, 0, -1):
                for i in range(1, r + 1):
                    R[r] = add(R[r], times(R[r - i], B[i]))
        z = [comb(2 * j, j)]
        for i in range(1, j):
            z = add(z, a[i], -2 * comb(2 * j, j + i))
        for i, m in enumerate(R[j]):
            if i > j and m:
                raise ArithmeticError("degree")
            if m:
                z = add(
                    z,
                    [0] * (j - i)
                    + [(-1) ** k * comb(j + i, k) for k in range(j + i + 1)],
                    -m,
                )
        a.append(divide(z, 2))
    return a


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


def without_table():
    from inverse_generate import generate
    from contour_area import area_counts
    from contour_tail import CUTOFF, finite, search, coarse

    n = 13
    B = generate(n, True)
    a = recover(B)
    c = area_counts(CUTOFF)
    q, T = F(1, 5), F(103, 100)
    radii = search(c, q, T, n + 1)
    s = finite(c, q, T, radii, n + 1)[-1] + coarse(q, F(51, 50), F(73, 100))[-1]
    b = low_bound(n, table=a, limit=25)
    k, d = negative(table=B)
    from chain_exclusion import proof

    if proof(7, B)[1] >= F(3, 4):
        raise ArithmeticError("exclusion")
    print("fresh", n, "orders", float(b), "minus", float(s / q**4), "det", k, float(d))
    if not (d < 0 and k == 6 and b > F("0.4993") and s / q**4 < F("0.1262")):
        raise ArithmeticError("new calculation")
    return b, s / q**4, k, d


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--fresh", action="store_true")
    if p.parse_args().fresh:
        without_table()
    else:
        from contour_tail import bounds

        m, d = negative()
        print("q=9/10", m, "by", m, "det sign", d < 0, "value", float(d))
        a = low_bound()
        b = 256 * bounds()[F(1, 4)][-1]
        if not a - b > F(1, 10):
            raise ArithmeticError("slope")
        print(
            "low q derivative / q^4",
            float(a),
            "minus",
            float(b),
            "at least",
            float(a - b),
        )
