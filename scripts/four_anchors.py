"""Four unit-circle anchors of the uniform-field pressure.

All inputs and all intermediate bounds are rational. Two anchors use
the zero-field solution and two use the imaginary-field solution.
"""

from fractions import Fraction as F
from functools import lru_cache
from thermal_schur import (
    input_jets,
    zero_field,
    log_integral_factor,
    interval,
    reduce_jets,
    subtract,
    poles,
)
from schur_fixed import fixed_interval
from two_temperatures import physical, rough_log, mul, add, scale, inv


@lru_cache(None)
def imaginary_square(Y=F(1, 2), terms=256, bits=90):
    """Exp[2 Re p(K,i*pi/2)-4K] for Y=exp(-4K)."""
    Y = F(Y)
    if not 0 < Y < 1 or terms < 1 or bits < 1:
        raise ValueError("0<Y<1 and positive order and precision required")
    return log_integral_factor(1 - Y * Y, (4 * Y / (1 + Y) ** 2) ** 2, terms, bits)


@lru_cache(None)
def residues(b, terms, bits):
    b = F(b)
    if not terms:
        return F(0), F(0), F(0)
    c = b / (1 + b * b)
    return tuple(
        zero_field(F(1, 2) + s * c, terms, bits)[0] ** 2 / 8 for s in (1, -1)
    ) + (imaginary_square(F(1, 2), min(terms, 2 * bits + 64), bits)[0] / 8,)


def known(s, weights):
    a, b, d = weights
    return (
        a * (1 + s) / (1 - s)
        + b * (1 - s) / (1 + s)
        + 2 * d * (1 - s * s) / (1 + s * s)
    )


def convert(jets, weights):
    """Convert Taylor series R=exp(F)/(1-s^2) into R2 less its four atoms."""
    out = []
    for a, r in jets:
        one = [F(1)] + [F(0)] * (len(r) - 1)
        s = [a, F(1)] + [F(0)] * (len(r) - 2)
        X = mul(s, s)
        ratio = mul(add(one, scale(X, -1)), inv(add(one, X)))
        inner = mul(mul(r, r), ratio)
        inner = subtract(inner, a, weights[:2])
        inner = add(inner, scale(ratio, -2 * weights[2]))
        out.append((a, inner))
    return out


def pressure(b, w, n, terms=4096, bits=80, fixed=96, imaginary=True):
    b, w = F(b), F(w)
    Y, _ = physical(b, w)
    weights = residues(b, terms, bits)
    if not imaginary:
        weights = weights[:2] + (F(0),)
    _, jets = input_jets(b, n)
    return pressure_from_jets(jets, w, Y, weights, bits, fixed)


def pressure_from_jets(jets, w, Y, weights, bits, fixed):
    target = convert(jets, weights)
    if fixed:
        l, h = fixed_interval(target, w, fixed)
    else:
        l, h = interval(reduce_jets(target), w)
    atoms = known(w, weights)
    factor = (1 - w**4) / (Y * w * w)
    unit = 1 << bits
    lo = F((factor * (l + atoms) * unit) // 1, unit)
    hi = -F((-factor * (h + atoms) * unit) // 1, unit)
    if lo <= 0:
        lo = factor * (l + atoms)
    return rough_log(lo, bits)[0] / 2, rough_log(hi, bits)[1] / 2


def both(b, w, n, bits=80, terms=25000, fixed=96):
    """Intersect the original and squared pressure intervals using common jets."""
    b, w = F(b), F(w)
    Y, _ = physical(b, w)
    mj, rj = input_jets(b, n)
    return intersect_jets(
        mj, rj, w, Y, residues(b, terms, bits), poles(b, terms, bits), bits, fixed
    )


def intersect_jets(mj, rj, w, Y, weights, ab, bits, fixed):
    """Used for both the two-temperature and fixed-temperature disks."""

    def schur(j):
        return fixed_interval(j, w, fixed) if fixed else interval(reduce_jets(j), w)

    a, d = pressure_from_jets(rj, w, Y, weights, bits, fixed)
    lo, hi = schur([(x, subtract(t, x, ab)) for x, t in rj])
    base = -subtract([F(0)], w, ab)[0]

    def power(v):
        return ((v + base) * (1 - w * w) / w) ** 2 / Y

    scale0 = 1 << bits
    l, h = F((power(lo) * scale0) // 1, scale0), -F((-power(hi) * scale0) // 1, scale0)
    if l > 0:
        a = max(a, rough_log(l, bits)[0] / 2)
    d = min(d, rough_log(h, bits)[1] / 2)
    if a > d:
        raise ArithmeticError("disjoint pressure bounds")
    ml, mu = schur(mj)
    return (a, d), (ml, min(F(1), mu))


if __name__ == "__main__":
    from thermal_schur import physical_box
    from strip_bounds import decimal_end

    for b, w in (
        (F(-3, 8), F(99, 100)),
        (F(-1, 3), F(3, 5)),
        (F(3, 28), F(8, 27)),
        (F(0), F(1, 2)),
    ):
        print("b,w", b, w)
        for key, (l, h) in (
            ("two", physical_box(b, w, 10, terms=32768, fixed=96)[0]),
            ("square", pressure(b, w, 10, terms=32768, imaginary=False)),
            ("four", pressure(b, w, 10, terms=32768)),
        ):
            print(
                key, decimal_end(l, False, 20), decimal_end(h, True, 20), float(h - l)
            )
