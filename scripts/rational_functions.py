"""Exact square roots when rational, and enclosures for rational logarithms."""

import math
from fractions import Fraction as F


def rational_root(f):
    ans = F(math.isqrt(f.numerator), math.isqrt(f.denominator))
    if ans * ans != f:
        raise ValueError("the requested positive square root is not rational")
    return ans


def small_log(t, terms):
    # 1 <= t <= 2, so 0 <= x <= 1/3.
    x = (t - 1) / (t + 1)
    assert 0 <= x <= F(1, 3)
    power, accum = x, F(0)
    for k in range(terms):
        accum += 2 * power / (2 * k + 1)
        power *= x * x
    return accum, accum + 2 * power / ((2 * terms + 1) * (1 - x * x))


def log_interval(t, terms=36):
    t = F(t)
    if t <= 0 or terms <= 0:
        raise ValueError("positive argument and term count required")
    if t < 1:
        a, b = log_interval(1 / t, terms)
        return -b, -a
    shift = t.numerator.bit_length() - t.denominator.bit_length()
    if t < 2**shift:
        shift -= 1
    a, b = small_log(t / 2**shift, terms)
    c, d = small_log(F(2), terms)
    return a + shift * c, b + shift * d
