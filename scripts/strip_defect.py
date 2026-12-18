"""First discrepancy of four consecutive all-plus strips. Exact endpoint paths."""

from fractions import Fraction as F
from strip_shanks import polybase
from strip_shanks import build, combine, save, compare
from argparse import ArgumentParser
from pathlib import Path


def path(s, c):
    """Return u^T H^s u - n*4^s/2 using a half-line path, H=J/a."""
    c = F(c)
    if s < 0:
        raise ValueError("nonnegative s required")
    k = s + 3
    a, b = c.numerator, c.denominator
    t = 2 * b
    row = [t + a] + [t] * (k - 1)
    for j in range(s):
        nxt = [(2 * t + 3 * a) * row[0] + t * row[1]]
        nxt.extend(t * (row[i - 1] + 2 * row[i] + row[i + 1]) for i in range(1, k - 1))
        nxt.append(t * (row[-2] + 3 * row[-1]))
        row = nxt
    return F(t * sum(row) + a * row[0], t ** (s + 2)) - F((2 * k + 1) * 4**s, 2)


def defect(s, Y):
    Y = F(Y)
    if Y == 0:
        return F(0)
    alpha = Y * (1 - Y)
    return 4 * alpha ** (2 * s + 2) * Y**4 * path(s, 1 / Y - 1)


def corrected(s, strips):
    D = 2 * s + 4
    b = polybase(D)
    t = defect(s, b) * D
    if t.denominator != 1:
        raise ArithmeticError("packing")
    return combine(s, strips, D, strict=False, extra={D: t.numerator})


def root(s, bits=40):
    lo, hi = F(0), F(2, 3)
    for _ in range(bits):
        t = (lo + hi) / 2
        v = path(s, t)
        if v < 0:
            lo = t
        else:
            hi = t
    return 1 / (1 + hi), 1 / (1 + lo)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("s", type=int)
    ap.add_argument("out", type=Path)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--through", type=int)
    ap.add_argument("--compare", type=Path)
    a = ap.parse_args()
    if a.cache:
        a.cache.mkdir(exist_ok=True, parents=True)
    D = 2 * a.s + 4
    strips = build(a.s, max(D, a.through or D), a.cache, True)
    rows = corrected(a.s, strips)
    if a.compare:
        compare(rows, a.compare)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    save(a.out, a.s, rows, "all-plus four-strip formula with pair correction")
    print("degree", D, "width", (a.s + 3) // 2, "root", tuple(map(float, root(a.s))))
