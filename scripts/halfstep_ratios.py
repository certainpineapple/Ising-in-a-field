"""Enclose finite plus-strip ratios. No numerical bound on the limiting rate is inferred."""

from argparse import ArgumentParser
from fractions import Fraction as F
from strip_real import reading


def finite(Y, X, lo=1, hi=5, k=28, bits=200):
    if lo < 1 or hi < lo:
        raise ValueError("require 1 <= lo <= hi")
    f = {m: reading(2 * m, k, Y, X, bits).p for m in range(lo, hi + 4)}
    B = {m: (f[m + 1] - f[m]) / 2 for m in range(lo, hi + 3)}
    d = {m: B[m + 1] - B[m] for m in range(lo, hi + 2)}
    for m in range(lo, hi + 1):
        if d[m].l <= 0 or d[m + 1].l <= 0 or d[m].l <= d[m + 1].h:
            raise ArithmeticError("unresolved positive differences or denominator")
        yield m, d[m + 1] / d[m], B[m] + d[m] * d[m] / (d[m] - d[m + 1])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("Y", type=F)
    p.add_argument("X", type=F)
    p.add_argument("--lo", type=int, default=1)
    p.add_argument("--hi", type=int, default=5)
    p.add_argument("--k", type=int, default=28)
    p.add_argument("--places", type=int, default=16)
    args = p.parse_args()
    print("l, finite d[l+1]/d[l], extrapolated reduced pressure")
    for m, R, B in finite(args.Y, args.X, args.lo, args.hi, args.k):
        print(m, R.text(args.places), B.text(args.places))
