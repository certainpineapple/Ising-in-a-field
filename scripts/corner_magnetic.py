"""Single-field magnetization certificate from local quadratic trials."""

from fractions import Fraction as F
from math import isqrt
from corner_verify import trial_poly


def sqrt_bounds(x, bits=124):
    if x < 0 or bits <= 0:
        raise ValueError("radicand or precision")
    scale = 1 << bits
    u = isqrt((x * scale * scale) // 1)
    return F(u, scale), F(u + 1, scale)


def exp_upper(x, bits=134):
    """Positive argument. Taylor sum and a geometric tail bound."""
    if not (x >= 0 and bits > 0):
        raise ValueError("exponent")
    x = F(-((-x * (1 << bits)) // 1), 1 << bits)
    t = s = F(1)
    n = 0
    while True:
        n += 1
        t *= x / n
        if 2 * x <= n + 1 and 2 * t * (1 << bits) <= 1:
            return F(-((-(s + 2 * t) * (1 << bits)) // 1), 1 << bits)
        s += t


def magnetic(poly, x, U, bits=124):
    """Assumes F_infty(q,x)^2 <= U and a+2bt+ct^2 <= F_infty(q,t)^2
    for ALL t>0. Verify the latter using corner_verify.trial_poly.
    """
    a, b, c = map(F, poly)
    D = 1 - x * x
    if not 0 < x < 1 or U <= 0:
        raise ValueError("parameters")
    delta = U - a - 2 * b * x - c * x * x
    flipped = U - c - 2 * b * x - a * x * x
    if min(delta, flipped) < 0:
        raise ArithmeticError("inconsistent pressure bound")
    dl, du = sqrt_bounds(delta, bits)
    fl, fu = sqrt_bounds(flipped, bits)
    lo = max(D * a + max(0, x * fl - du) ** 2 / D, D * c + max(0, x * dl - fu) ** 2 / D)
    hi = D * a + (du + x * fu) ** 2 / D
    lo = max(F(0), lo / U)
    hi = min(F(1), hi / U)
    if lo > hi:
        raise ArithmeticError("empty magnetization interval")
    return lo, hi


def from_upper_pressure(w, p_hi):
    x = F(w["X"])
    U = F(w["q"]) ** 2 * x * exp_upper(2 * F(p_hi))
    return magnetic(trial_poly(w), x, U)
