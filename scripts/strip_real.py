"""Certified finite all-plus strip readings and their field derivatives.
Exact fractions. Optional reference intervals are independent of the strip estimates.
"""

from argparse import ArgumentParser
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from strip_arithmetic import I, validate
from intervals import ln_bounds
from strip_arithmetic import Jet, minors, intersect
from strip_shanks import count
from strip_arithmetic import enclose, DEFAULT


def open_data(s, k, Y, X):
    """Z_{s,k}, Z_{s,k+1} and mean number of minus sites for both rectangles."""
    if s < 2 or k < 1:
        raise ValueError("s>=2, k>=1 required")
    a, b = Y.numerator, Y.denominator
    p, q = X.numerator, X.denominator
    D = q * b * b
    h = s // 2
    size = 1 << h
    v = [1] + [0] * (size - 1)
    mark = [0] * size

    def sweep(odd):
        for i in range(h - 1, -1, -1) if odd else range((s - 1) // 2):
            jump = 1 << i
            other = (jump >> 1) if odd else (jump << 1)
            for lo in range(0, size, 2 * jump):
                for x in range(lo, lo + jump):
                    y = x + jump
                    u, w = v[x], v[y]
                    f, g = mark[x], mark[y]
                    mult = p * b if x & other else p * a
                    v[x] = D * (u + w)
                    v[y] = mult * (a * u + b * w)
                    mark[x] = D * (f + g)
                    mark[y] = mult * (a * f + b * g) + v[y]
        if not odd and s % 2 == 0:
            for x in range(size // 2):
                y = x + size // 2
                v[x] += v[y]
                mark[x] += mark[y]
                v[y] = mark[y] = 0

    vals = []
    for i in range(1, k + 2):
        sweep(True)
        if i >= k:
            z = sum(v)
            vals.append((F(z, D ** count(s, i)), F(sum(mark), z)))
        if i <= k:
            sweep(False)
    return vals


def reading(s, k, Y, X, bits=200):
    validate(Y, X, bits)
    (f, c), (g, d) = open_data(s, k, Y, X)
    l, h = ln_bounds(g / f, bits + 12)
    r = (count(s, k) + count(s, k + 1) + s - 1) * X ** (2 * k) / (1 - X)
    return Jet(
        I(l - r / (2 * k), h + r / (2 * k)).round(bits),
        I(2 * (c - d) - 2 * r, 2 * (c - d) + 2 * r).round(bits),
    )


def shift(values, b):
    if b == 1:
        return values[0]
    if b not in (2, 3) or len(values) < 2 * b - 1:
        raise ValueError("insufficient data")
    D, S = minors(values[:5] if b == 3 else values[:3] + values[:2])[b - 2]
    if S.p.l <= 0 <= S.p.h:
        return None
    return values[0] + D / S


def readings(lo, hi, Y, X, k=36, bits=224):
    if lo < 2 or hi < lo:
        raise ValueError("need 2<=lo<=hi")
    data = [reading(j, k, Y, X, bits) for j in range(lo, hi + 6)]
    h = [b - a for a, b in zip(data, data[1:])]
    return {s: [shift(h[s - lo :], b) for b in (1, 2, 3)] for s in range(lo, hi + 1)}


def errors(data, ref):
    exact = Jet(I(*ref["P"]), I(*ref["M"]) - 1)
    return {
        s: [None if u is None else exact - u for u in row] for s, row in data.items()
    }


def display(x):
    def end(t, mode):
        with localcontext() as ctx:
            ctx.prec = 13
            ctx.rounding = mode
            return format(Decimal(t.numerator) / Decimal(t.denominator), "E")

    return "[" + end(x.l, ROUND_FLOOR) + ", " + end(x.h, ROUND_CEILING) + "]"


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("Y", type=F)
    ap.add_argument("X", type=F)
    ap.add_argument("--k", type=int, default=36)
    ap.add_argument("--bits", type=int, default=224)
    ap.add_argument("--table", default=DEFAULT)
    a = ap.parse_args()
    data = readings(a.lo, a.hi, a.Y, a.X, a.k, a.bits)
    ref = enclose(a.Y, a.X, bits=a.bits, table=a.table)
    eps = errors(data, ref)
    for s, row in eps.items():
        print("s", s)
        for b, z in enumerate(row, 1):
            if z is None:
                print(b, "undefined interval")
                continue
            if b == 1:
                intersect(z.p, I(0, 2 * a.X ** (s + 1)))
            print(b, "p-estimate", display(z.p), "M-estimate", display(z.h))
        if s > a.lo and row[1] is not None:
            prev = eps[s - 1][1]
            if prev is not None and not (prev.p.l <= 0 <= prev.p.h):
                print("ratio", display(row[1].p / prev.p))
