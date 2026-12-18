"""Positive-field magnetization and pressure intervals using two auxiliary fields.
The higher fields are optional for the disk expansion. They tighten weak-field
intervals by concavity and an independently bounded zero-field reference.
"""

from fractions import Fraction as F
from decimal import Decimal, localcontext
from functools import partial
from temperature_bounds import exp_bounds, from_couplings
from thermal_schur import physical_box, zero_field, rough_log
from strip_bounds import decimal_end


def zero_pressure(K, terms=32768):
    kd = Decimal(str(K))
    with localcontext() as ctx:
        ctx.prec = max(48, len(kd.as_tuple().digits) + 6)
        yl, yh = exp_bounds(-4 * kd, ctx.prec)
    # Normalized exp(f) increases with Y by the nonnegative coefficients.
    r = zero_field(yl, terms)[0]
    s = zero_field(yh, terms)[1]
    return 2 * F(kd) + rough_log(r, 90)[0], 2 * F(kd) + rough_log(s, 90)[1]


def tighten(H, x, y, zero, target, first, second):
    """GHS bounds for 0<2H<x<y. All scalar operations are exact."""
    if not 0 < 2 * H < x < y:
        raise ValueError("need positive fields with 2H<x<y")
    p0l, p0u = zero
    (pl, pu), (ml, mu) = target
    (xl, xu), (al, au) = first
    (yl, yu), (bl, bu) = second
    # The secant of M is a lower bound for M'(x-). The pressure
    # increment gives another bound using the supporting line at x.
    slope = max(F(0), (bl - au) / (y - x), 2 * ((yl - xu) / (y - x) - au) / (y - x))

    def upper(s):
        return au - slope * (x - s)

    ml = max(
        ml,
        H * al / x,
        (pl - p0u) / H,
        (xl - p0u - (x - 2 * H) * upper(x / 2 + H)) / (2 * H),
    )
    mu = min(mu, upper(H), (2 * (xu - p0l) - (x - H) * al) / x)
    pl = max(pl, p0l + H * ml / 2, xl - (x - H) * upper((H + x) / 2))
    pu = min(pu, p0u + H * min(mu, upper(H / 2)), xu - (x - H) * (ml + al) / 2)
    ml = max(ml, (pl - p0u) / H)
    if ml > mu or pl > pu:
        raise ArithmeticError("intervals are inconsistent")
    return (pl, pu), (ml, mu)


def weak(K, H, x, y, n=10, bits=20, terms=32768):
    solver = partial(physical_box, terms=terms, pole_bits=50, fixed=100)
    zero = zero_pressure(K, terms)
    boxes = [from_couplings(K, u, n, bits, solver=solver) for u in (H, x, y)]
    final = tighten(*(F(str(v)) for v in (H, x, y)), zero, *boxes)
    return zero, boxes, final


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--refine", action="store_true", help="reproduce the order-20 example"
    )
    args = ap.parse_args()

    def show(pair):
        return (
            str(decimal_end(pair[0], False, 14))
            + "  "
            + str(decimal_end(pair[1], True, 14))
        )

    if args.refine:
        zero = zero_pressure(".44", 150000)
        solver = partial(physical_box, terms=150000, pole_bits=57, fixed=90)
        boxes = [
            from_couplings(".44", u, 20, 20, solver=solver)
            for u in (".01", ".11", ".12", ".16")
        ]
        left, right = (
            tighten(F(".01"), F(u), F(".16"), zero, boxes[0], b, boxes[-1])
            for u, b in zip((".11", ".12"), boxes[1:3])
        )
        final = tuple((max(l, a), min(h, b)) for (l, h), (a, b) in zip(left, right))
        labels = ("target", "0.11", "0.12", "0.16", "tightened")
    else:
        zero, boxes, final = weak("0.44", "0.01", "0.20", "0.28")
        labels = ("target", "0.20", "0.28", "tightened")
    print("p(K,0)", show(zero))
    if any(a > b for a, b in final):
        raise ArithmeticError("empty intersection")
    for name, (p, m) in zip(labels, boxes + [final]):
        print(name, "p", show(p), "M", show(m))
