"""Exact intervals, first derivatives and small Hankel matrices."""

from fractions import Fraction as F
from pathlib import Path
from dataclasses import dataclass
import json
from intervals import ln_bounds, I

DEFAULT = Path(__file__).resolve().parents[1] / "data" / "pressure46.json"


def validate(Y, X, bits):
    if not (
        isinstance(Y, F)
        and isinstance(X, F)
        and 0 < Y < 1
        and 0 < X < 1
        and type(bits) is int
        and bits >= 20
    ):
        raise ValueError("use rational 0<Y,X<1 and at least 20 bits")


def pd(a):
    """Strict positive definiteness by symmetric elimination in exact arithmetic."""
    c = [v[:] for v in a]
    for i in range(len(a)):
        if c[i][i] <= 0:
            return False
        for j in range(i + 1, len(a)):
            b = c[j][i] / c[i][i]
            for k in range(j, len(a)):
                c[j][k] -= b * c[i][k]
                c[k][j] = c[j][k]
    return True


@dataclass
class Jet:
    p: I
    h: I

    def __add__(self, z):
        return Jet(self.p + z.p, self.h + z.h)

    def __sub__(self, z):
        return Jet(self.p - z.p, self.h - z.h)

    def __mul__(self, z):
        if isinstance(z, Jet):
            return Jet(self.p * z.p, self.p * z.h + self.h * z.p)
        return Jet(self.p * z, self.h * z)

    def __truediv__(self, z):
        if isinstance(z, Jet):
            r = self.p / z.p
            return Jet(r, (self.h - r * z.h) / z.p)
        return Jet(self.p / z, self.h / z)


def minors(v):
    # Shifting all five inputs by a common number translates the inferred pressure.
    # Centering on the first input allows the interval arithmetic to keep more bits.
    z = v[0]
    zero = Jet(I(0), I(0))
    a, b, c, d, e = [zero] + [t - z for t in v[1:]]
    u = a + c - b * 2
    w = b + d - c * 2
    t = c + e - d * 2
    two = a * c - b * b
    three = a * (c * e - d * d) - b * (b * e - c * d) + c * (b * d - c * c)
    return [(two, u), (three, u * t - w * w)]


def intersect(x, y):
    return I(max(x.l, y.l), min(x.h, y.h))


def enclose(Y, X, d=None, negative=False, bits=160, table=DEFAULT):
    if not all(isinstance(t, F) and 0 < t < 1 for t in (X, Y)):
        raise ValueError("require rational X,Y strictly between zero and one")
    a = json.loads(Path(table).read_text("utf8"))
    rows = a["rows"]
    if d is None:
        d = len(rows) - 1
    if type(d) != int or not 1 <= d < len(rows) or d >= a["first_excluded"]:
        raise ValueError("degree outside the table or the verified range")
    if type(bits) != int or bits < 16:
        raise ValueError("need at least 16 bits")
    c = F(0)
    m = F(1)
    for j, row in enumerate(rows[1 : d + 1], 1):
        if len(row) != 2 * j + 1 or not all(type(t) == int for t in row):
            raise ValueError("invalid coefficient row")
        b = F(0)
        for t in reversed(row):
            b = b * Y + t
        if abs(b) > 1:
            raise ArithmeticError("inconsistent coefficient")
        term = b * X**j
        c += term / j
        m -= 2 * term
    g, h = ln_bounds(1 / (Y * X), bits + 4)
    tail = X ** (d + 1) / (1 - X)
    ep = tail / (d + 1)
    lo = max(0, m - 2 * tail)
    hi = min(1, m + 2 * tail)
    if lo > hi:
        raise ArithmeticError("empty interval")
    return {
        "degree": d,
        "p": (g / 2 + c - ep, h / 2 + c + ep),
        "P": (c - ep, c + ep),
        "M": (-hi, -lo) if negative else (lo, hi),
        "ep": ep,
        "em": 2 * tail,
    }
