"""Outward bounds for arbitrary decimal Kx,Ky,H in the axial disk."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt

from axial_disk import box
from strip_bounds import decimal_end
from temperature_bounds import exp_bounds, grid, make_pair


def horizontal(Y, b, bits, up):
    """Choose Yx on the correct side with rational hot-chain eigenvalues."""
    if not b:
        return grid(Y, bits, up)
    d = (1 - b) ** 2 + 4 * b * Y
    extra = max(0, b.denominator.bit_length() - abs(b.numerator).bit_length())
    scale = 1 << (bits + extra + 4)
    i = isqrt((d.numerator * scale**2) // d.denominator)
    if (b > 0) == up and i * i * d.denominator < d.numerator * scale**2:
        i += 1
    return (F(i, scale) ** 2 - (1 - b) ** 2) / (4 * b)


def enclose(kx, h, n=4, ky=None, bits=34, fixed=90):
    """Kx and Ky are positive couplings. The field may have either sign."""
    kx, ky, h = [Decimal(str(t)) for t in (kx, kx if ky is None else ky, h)]
    if (
        not all(t.is_finite() for t in (kx, ky, h))
        or min(kx, ky) <= 0
        or not h
        or bits < 2
        or n < 1
    ):
        raise ValueError(
            "Kx,Ky>0, H nonzero, positive order and sufficient precision required"
        )
    while True:
        with localcontext() as ctx:
            ctx.prec = max(
                bits // 3 + 15, *(len(t.as_tuple().digits) + 5 for t in (kx, ky, h))
            )
            xl, xh = exp_bounds(-4 * kx, ctx.prec)
            yl, yh = exp_bounds(-4 * ky, ctx.prec)
            sl, sh = exp_bounds(-2 * h.copy_abs(), ctx.prec)
        pair = (
            make_pair(yl, yh, sl, sh, bits)
            if 0 < yl <= yh < 1 and 0 < sl <= sh < 1
            else None
        )
        if pair:
            (bl, sl), (bu, su) = pair
            yhx = horizontal(xh, bl, bits, True)
            ylx = horizontal(xl, bu, bits, False)
            if 0 < ylx <= xl <= xh <= yhx < 1:
                break
        bits *= 2
    left = box(bl, sl, n, Yx=yhx, bits=bits + 40, fixed=fixed)
    right = box(bu, su, n, Yx=ylx, bits=bits + 40, fixed=fixed)
    p = left[0][0], right[0][1]
    m = left[1][0], right[1][1]
    if p[0] > p[1] or m[0] > m[1]:
        raise ArithmeticError("intervals are inconsistent")
    return p, (-m[1], -m[0]) if h < 0 else m


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("K")
    ap.add_argument("H")
    ap.add_argument("--ky", help="vertical coupling, default equal to K")
    ap.add_argument("-n", type=int, default=4)
    ap.add_argument("--bits", type=int, default=34)
    ap.add_argument("--digits", type=int, default=16)
    args = ap.parse_args()
    for key, (l, h) in zip(
        ("p", "M"), enclose(args.K, args.H, args.n, args.ky, args.bits)
    ):
        print(
            key, decimal_end(l, False, args.digits), decimal_end(h, True, args.digits)
        )
