"""Exact Bernstein coordinates for the majority probabilities.

Rows are integers lambda[n,r]; divide by C(2n,n) C(4n,r).
--fresh generates coefficients by the rectangular arithmetic tensor sweep.
"""

from fractions import Fraction as F
from math import comb
from pressure_inverse import add, times, series_table, load_table


def from_pressure(A):
    """Use the field coefficients in Y=q^2."""
    out = [[1]]
    for n in range(1, len(A)):
        poly = [comb(2 * n, n)] + [0] * (2 * n)
        for j in range(1, n + 1):
            poly = add(poly, A[j], -2 * comb(2 * n, n + j))
        if any(poly[2 * n + 1 :]):
            raise ArithmeticError("degree")
        out.append(
            [
                sum(c * comb(4 * n - 2 * i, r) for i, c in enumerate(poly[: 2 * n + 1]))
                for r in range(4 * n + 1)
            ]
        )
    return out


def from_inverse(B):
    """Use m_n(v) = [z^n] B(z,v)^(2n), then v=u(2+u)."""
    powers = [[1]] + [[0] for _ in B[1:]]
    out = [[1]]
    for n in range(1, len(B)):
        for _ in range(2):
            for j in range(len(B) - 1, 0, -1):
                for i in range(1, j + 1):
                    powers[j] = add(powers[j], times(powers[j - i], B[i]))
        row = [0] * (4 * n + 1)
        for j, c in enumerate(powers[n]):
            if c:
                for r in range(n + j + 1):
                    row[n + j + r] += c * comb(n + j, r) * 2 ** (n + j - r)
        out.append(row)
    return out


def elevate(prev, n):
    """Unnormalized coordinates at degree 4n, including C(2n,n)."""
    if len(prev) != 4 * n - 3 or n < 1:
        raise ValueError("previous row")
    a = times(prev, [1, 4, 6, 4, 1])
    return [F((4 * n - 2) * v, n) for v in a]


def coordinates(rows):
    if not rows or rows[0] != [1]:
        raise ValueError("missing zero row")
    gamma = [[F(1)]]
    keep = [[F(1)]]
    for n, row in enumerate(rows[1:], 1):
        if len(row) != 4 * n + 1 or any(type(v) != int for v in row):
            raise ValueError("row format")
        old = elevate(rows[n - 1], n)
        g = [F(v, comb(2 * n, n) * comb(4 * n, r)) for r, v in enumerate(row)]
        if g != sorted(g) or any(g[:n]) or g[-4:] != [1] * 4 or g[n] <= 0 or g[-5] >= 1:
            raise ArithmeticError(("monotonicity or endpoints", n))
        if any(c > d for c, d in zip(row, old)):
            raise ArithmeticError(("survival", n))
        gamma.append(g)
        keep.append([F(c, d) if d else F(0) for c, d in zip(row, old)])
    return gamma, keep


def survival(rows, q):
    """Propagate live mass by four independent trials per step."""
    q = F(q)
    if not 0 <= q <= 1:
        raise ValueError("0 <= q <= 1")
    gamma, keep = coordinates(rows)
    step = [comb(4, k) * (1 - q) ** k * q ** (4 - k) for k in range(5)]
    live = [F(1)]
    d = [F(1)]
    for n in range(1, len(rows)):
        live = [a * b for a, b in zip(times(live, step), keep[n])]
        for r, p in enumerate(live):
            target = comb(4 * n, r) * (1 - q) ** r * q ** (4 * n - r) * gamma[n][r]
            if p != target:
                raise ArithmeticError((n, r, p, target))
        d.append(sum(live))
    return d


def intervals(d, t, atom=0):
    """Rational M and p-2K-h enclosures. atom may be any lower bound on M0.
    p uses the positive series tail x^(N+1)/(2(N+1)(1-x)) times b_(N+1).
    """
    t = F(t)
    atom = F(atom)
    if not 0 < t <= 1 or not 0 <= atom <= d[-1]:
        raise ValueError("t or atom")
    x = 1 - t * t
    M, weight, P = t, t, F(0)
    for n, c in enumerate(d[1:], 1):
        w = F(comb(2 * n, n), 4**n) * x**n
        M += t * w * c
        weight += t * w
        P += w * (1 - c) / (2 * n)
    m = len(d)
    tail = F(comb(2 * m, m), 4**m) * x**m / (2 * m)
    return (M + (1 - weight) * atom, M + (1 - weight) * d[-1]), (
        P + (1 - d[-1]) * tail,
        P + (1 - atom) * tail / (t * t),
    )


def main():
    from argparse import ArgumentParser

    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=46)
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--q", type=F, default=F(2, 5))
    ap.add_argument("--t", type=F, default=F(3, 5))
    args = ap.parse_args()
    if not 1 <= args.n <= 46 and not (args.fresh and args.n >= 1):
        ap.error("use --fresh beyond the stored 46 orders")
    if args.fresh:
        from inverse_generate import generate

        rows = from_inverse(generate(args.n))
    else:
        rows = from_pressure(series_table()[: args.n + 1])
        if rows != from_inverse(load_table()[: args.n + 1]):
            raise ArithmeticError("transforms from related inputs disagree")
    d = survival(rows, args.q)
    print(
        "rows",
        args.n + 1,
        "checked entries",
        sum(map(len, rows)),
        "ell_N",
        float(d[-1]),
    )
    print("gamma_2", coordinates(rows)[0][2] if args.n >= 2 else "unavailable")
    from intervals import decimal

    for name, (a, b) in zip(("M", "p-2K-h"), intervals(d, args.t)):
        print(name, decimal(a, 15, False), decimal(b, 15, True), "width", float(b - a))


if __name__ == "__main__":
    main()
