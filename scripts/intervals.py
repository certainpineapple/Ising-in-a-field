"""Exact interval arithmetic, logarithms and integer strip transfer."""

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


def row_transfer(m, q, X):
    """Apply ordinary and diagonal layers after clearing the same denominator."""
    a, b = q.numerator, q.denominator
    u, v = X.numerator, X.denominator
    N = 1 << m
    rows = range(N)
    broken = [(s ^ ((s >> 1) | ((s & 1) << (m - 1)))).bit_count() for s in rows]
    field = [u ** s.bit_count() * v ** (m - s.bit_count()) for s in rows]
    factor = [z * a**j * b ** (m - j) for j, z in zip(broken, field)]
    pairs = [[(s, s + (1 << i)) for s in rows if not s & (1 << i)] for i in range(m)]

    def axial(vector):
        z = list(vector)
        for plane in pairs:
            for i, j in plane:
                r, t = z[i], z[j]
                z[i], z[j] = b * r + a * t, a * r + b * t
        return [r * t for r, t in zip(z, factor)]

    # For new bit t_i the two old neighbors are s_i and s_(i+1).
    # Retain s_0 until closing the last bond.
    aa, ab, bb = a * a, a * b, b * b

    def diagonal(vector):
        result = [0] * N
        for first in (0, 1):
            z = [vector[s] if s & 1 == first else 0 for s in rows]
            for pos, plane in enumerate(pairs):
                for i, j in plane:
                    r, t = z[i], z[j]
                    other = (i >> (pos + 1)) & 1 if pos + 1 < m else first
                    if other:
                        z[i], z[j] = ab * r + aa * t, ab * r + bb * t
                    else:
                        z[i], z[j] = bb * r + ab * t, aa * r + ab * t
            result = [r + t for r, t in zip(result, z)]
        return [r * t for r, t in zip(result, field)]

    return axial, diagonal, b ** (2 * m) * v**m


class I:
    """Simple closed rational interval."""

    __slots__ = ("l", "h")

    def __init__(self, l, h=None):
        self.l = F(l)
        self.h = F(h) if h is not None else self.l
        if self.l > self.h:
            raise ArithmeticError("empty interval")

    def __add__(self, o):
        if isinstance(o, I):
            return I(self.l + o.l, self.h + o.h)
        return I(self.l + o, self.h + o)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, I):
            a, b, c, d = self.l, self.h, o.l, o.h
            p = a * c, a * d, b * c, b * d
            return I(min(p), max(p))
        return I(self.l * o, self.h * o) if o >= 0 else I(self.h * o, self.l * o)

    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, I):
            if o.l <= 0 <= o.h:
                raise ArithmeticError("denominator contains zero")
            return self * I(1 / o.h, 1 / o.l)
        return self * (1 / F(o))

    def round(self, bits):
        s = 1 << bits
        return I(F((self.l * s) // 1, s), F(-((-self.h * s) // 1), s))

    def text(self, d):
        return "[" + decimal(self.l, d, False) + ", " + decimal(self.h, d, True) + "]"


def upper_root(z, m, bits=36):
    """Round the positive m-th root upward, with relative error <= 2^-bits."""
    if not 0 < z < 1 or type(m) is not int or m < 1 or bits < 1:
        raise ValueError("require 0<z<1, m>=1 and positive bit count")
    a = z.numerator.bit_length() - z.denominator.bit_length()
    scale = 1 << (bits + 1 + (1 - a + m - 1) // m)
    lo, hi = 0, scale
    rhs = z.numerator * scale**m
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**m * z.denominator >= rhs:
            hi = mid
        else:
            lo = mid
    return F(hi, scale)
