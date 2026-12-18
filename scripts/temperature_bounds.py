"""Intervals for decimal K,H, or rational Y=exp(-4K), X=exp(-2|H|).

Uses monotonicity of both physical observables in the positive quadrant.
The two nearby evaluation points have dyadic w and b, so all arithmetic
after bracketing exp() is rational except certified logarithms.
"""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt

from strip_bounds import decimal_end
from two_temperatures import evaluate


def exp_bounds(t, digits):
    with localcontext() as ctx:
        ctx.prec = digits
        u = t.exp()
        if not u.is_normal():
            raise ArithmeticError("exponent outside the Decimal range")
        return F(u.next_minus()), F(u.next_plus())


def grid(x, bits, up):
    scale = 1 << bits
    k = -((-x * scale) // 1) if up else (x * scale) // 1
    return F(k, scale)


def node(Y, w, bits, up):
    """Choose b on the given side of the exact node at w."""
    if Y == F(1, 2):
        return F(0)
    c = (2 * Y - 1) * w / (1 + w * w)
    scale = 1 << bits
    lo, hi = -scale, scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        residual = (
            mid * scale * c.denominator - (scale * scale + mid * mid) * c.numerator
        )
        if residual == 0:
            return F(mid, scale)
        if residual < 0:
            lo = mid
        else:
            hi = mid
    return F(hi if up else lo, scale)


def make_pair(Ylo, Yhi, wlo, whi, bits):
    """Lower p,M at the upper Y,w, upper p,M at the lower Y,w."""
    if not (0 < Ylo <= Yhi < 1 and 0 < wlo <= whi < 1):
        raise ValueError("require Y,w strictly between 0 and 1")
    low_w = grid(wlo, bits, False)
    high_w = grid(whi, bits, True)
    if not (0 < low_w <= high_w < 1):
        return None
    low_b, high_b = node(Ylo, low_w, bits, False), node(Yhi, high_w, bits, True)
    if abs(low_b) >= low_w or abs(high_b) >= high_w:
        return None
    return (high_b, high_w), (low_b, low_w)


def enclose(pair, n, bits, negative=False, solver=evaluate):
    left, right = pair
    ab = solver(*left, n, bits=bits)
    cd = solver(*right, n, bits=bits) if right != left else ab
    p = ab[0][0], cd[0][1]
    m = max(F(0), ab[1][0]), min(F(1), cd[1][1])
    if p[0] > p[1] or m[0] > m[1]:
        raise ArithmeticError("inconsistent interval")
    return p, (-m[1], -m[0]) if negative else m


def from_activities(Y, X, n, bits=90, negative=False):
    Y, X = F(Y), F(X)
    if not (0 < X < 1 and 0 < Y < 1 and n >= 1 and bits > 0):
        raise ValueError("require 0<X,Y<1, positive n and bits")
    while True:
        scale = 1 << bits
        u = F(isqrt((X.numerator * scale**2) // X.denominator), scale)
        v = u if u * u == X else u + F(1, scale)
        pair = make_pair(Y, Y, u, v, bits) if 0 < u <= v < 1 else None
        if pair:
            return enclose(pair, n, bits + 20, negative)
        bits *= 2


def from_couplings(K, H, n, bits=90, solver=evaluate):
    """Decimal strings specify the exact dimensionless couplings."""
    K, H = Decimal(str(K)), Decimal(str(H))
    if not (
        K.is_finite() and H.is_finite() and K > 0 and H != 0 and n >= 1 and bits > 0
    ):
        raise ValueError(
            "require positive finite K, finite nonzero H, positive n and bits"
        )
    while True:
        digits = max(
            bits // 3 + 14, len(K.as_tuple().digits) + 4, len(H.as_tuple().digits) + 4
        )
        with localcontext() as ctx:
            ctx.prec = digits
            a, b = exp_bounds(-4 * K, digits)
            c, d = exp_bounds(-H.copy_abs(), digits)
        pair = (
            make_pair(a, b, c, d, bits) if 0 < a <= b < 1 and 0 < c <= d < 1 else None
        )
        if pair:
            return enclose(pair, n, bits + 20, H < 0, solver)
        bits *= 2


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("K")
    ap.add_argument("H")
    ap.add_argument("-n", type=int, default=10)
    ap.add_argument("--bits", type=int, default=90)
    ap.add_argument("--digits", type=int, default=18)
    ap.add_argument(
        "--schur",
        action="store_true",
        help="also intersect the two-point positive-real bounds",
    )
    ap.add_argument(
        "--terms",
        type=int,
        default=4096,
        help="zero-field terms in the Schur method (0 for none)",
    )
    args = ap.parse_args()
    if args.schur:
        from thermal_schur import physical_box

        def both(b, w, n, bits):
            slow = evaluate(b, w, n, bits)
            alt = physical_box(
                b,
                w,
                n,
                bits=bits,
                terms=args.terms,
                fixed=bits,
                pole_bits=max(60, bits),
            )
            return tuple((max(x, u), min(y, v)) for (x, y), (u, v) in zip(slow, alt))

        solver = both
    else:
        solver = evaluate
    box = from_couplings(args.K, args.H, args.n, args.bits, solver=solver)
    for key, (lo, hi) in zip(("p", "M"), box):
        print(
            key, decimal_end(lo, False, args.digits), decimal_end(hi, True, args.digits)
        )
