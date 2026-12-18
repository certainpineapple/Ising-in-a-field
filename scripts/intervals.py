"""Exact interval arithmetic and logarithms."""

from fractions import Fraction as F
from functools import lru_cache


def decimal(d, places, up):
    unit = 10**places
    n = -((-d * unit) // 1) if up else (d * unit) // 1
    return (
        ("-" if n < 0 else "")
        + str(abs(n) // unit)
        + "."
        + str(abs(n) % unit).zfill(places)
    )


def atanh2(t, bits):
    """Bound 2*atanh(t) for a small nonnegative rational t."""
    if not (0 <= t <= F(1, 2)):
        raise ValueError("series outside range")
    z = t
    j = 1
    val = F(0)
    while True:
        val += 2 * z / j
        j += 2
        z *= t * t
        rest = 2 * z / (j * (1 - t * t))
        if rest <= F(1, 1 << bits):
            return val, val + rest


@lru_cache(None)
def ln2(bits):
    return atanh2(F(1, 3), bits)


def ln_bounds(x, bits=75):
    x = F(x)
    if x <= 0:
        raise ValueError("log requires positive x")
    if x < 1:
        lo, hi = ln_bounds(1 / x, bits)
        return -hi, -lo
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << k):
        k -= 1
    scale = 1 << (bits + 4)
    u = F((x * scale) // (1 << k), scale)
    lo, hi = atanh2((u - 1) / (u + 1), bits + 4)
    a, b = ln2(bits + 4 + k.bit_length())
    return lo + k * a, hi + k * b + F(1, scale)
