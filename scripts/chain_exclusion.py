"""Obstruction to a positive average over one-dimensional Ising magnetizations."""

from fractions import Fraction as F
from pressure_inverse import load_table, evalpoly, times, add
from matching_moments import power
from math import comb, lcm, factorial, gcd


def det(A):
    old = 1
    for k in range(len(A) - 1):
        a = A[k][k]
        if a == 0:
            raise ArithmeticError("need pivot")
        for i in range(k + 1, len(A)):
            for j in range(k + 1, len(A)):
                x, r = divmod(a * A[i][j] - A[i][k] * A[k][j], old)
                if r:
                    raise ArithmeticError("nonexact pivot")
                A[i][j] = x
        old = a
    return A[-1][-1]


def exclusion(d=6, B=None):
    n = 2 * d - 2
    B = (load_table() if B is None else B)[: n + 1]
    if len(B) != n + 1:
        raise ValueError("degree")
    h = lcm(*(comb(2 * i, i) for i in range(n + 1)))
    vals = []
    N = d * (d - 1)
    for v in range(N + 1):
        a = [1] + [evalpoly(r, v) for r in B[1:]]
        b = [power(a, 2 * j, j)[j] * (h // comb(2 * j, j)) for j in range(n + 1)]
        vals.append(det([b[i : i + d] for i in range(d)]))
    P = []
    c = [1]
    for k in range(N + 1):
        P = add(P, c, vals[0] * (factorial(N) // factorial(k)))
        c = times(c, [-k, 1])
        vals = [z - y for y, z in zip(vals, vals[1:])]
    while P and P[-1] == 0:
        P.pop()
    u = gcd(*P)
    return [x // u for x in P]


def scaled_value(P, v):
    v = F(v)
    a, b = v.numerator, v.denominator
    x = 0
    p = 1
    for y in P[::-1]:
        x = x * a + y * p
        p *= b
    return x


def shifted(P, h):
    # Positive multiple of P(h+z) for rational h.
    h = F(h)
    a, b = h.numerator, h.denominator
    R = []
    p = 1
    for x in reversed(P):
        R = add([a * r for r in R] + [0], [0] + [b * r for r in R])
        R[0] += x * p
        p *= b
    return R


def proof(d, B=None, *, polynomial=None):
    h, count, lo, hi = {
        7: (F(0), 6, "0.74990109613660", "0.74990109613662"),
        16: (F(0), 78, "0.58945005287502", "0.58945005287503"),
        24: (F(3, 2), 56, "0.57081267132657", "0.57081267132659"),
    }[d]
    P = exclusion(d, B) if polynomial is None else polynomial
    R = shifted(P, h)
    signs = [int(x > 0) for x in R if x]
    if (
        not R[0] < 0 < R[-1]
        or len(P) != 1 + (d - 1) * (d - 2)
        or signs.count(0) != count
        or signs != sorted(signs)
    ):
        raise ArithmeticError("Descartes check")
    lo, hi = F(lo), F(hi)
    if not (
        h < 1 / hi**2 - 1
        and scaled_value(P, 1 / hi**2 - 1) < 0 < scaled_value(P, 1 / lo**2 - 1)
    ):
        raise ArithmeticError("root bracket")
    return lo, hi


if __name__ == "__main__":
    from argparse import ArgumentParser
    from intervals import decimal

    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    a = p.parse_args()
    for d in [7, 16, 24] if a.full else [7, 16]:
        l, h = proof(d)
        print(
            d,
            "critical value for this minor between",
            decimal(l, 14, False),
            decimal(h, 14, True),
            flush=True,
        )
