"""Enclose pressure and magnetization from the probabilities of finite majorities."""

from fractions import Fraction as F
from math import comb
from intervals import ln_bounds, decimal
from matching_moments import moments
from contour_response import magnet0


def beta(n):
    return F(comb(2 * n, n), 4**n)


def distribution(q, n=46):
    # d[j] is Pr(size > j), with the infinite mass included.
    d = [a / beta(j) for j, a in enumerate(moments(q, n))]
    p = [a - b for a, b in zip(d, d[1:])]
    if d[0] != 1 or d[-1] <= 0 or min(p) <= 0 or p[0] != F(q) ** 4:
        raise ArithmeticError("invalid mass")
    return p, d[-1]


def atom(q, bits):
    q = F(q)
    if not 0 < q < 1 or bits < 16:
        raise ValueError("q or precision")
    if (1 - q * q) <= 2 * q:
        return F(0), F(0)
    lo, hi = magnet0(q, bits)
    return lo, min(F(1), hi)


def enclose(q, y, n=46, bits=112):
    """Use q=exp(-2K), y=exp(-h). At y=1 use the right magnetization."""
    q, y = F(q), F(y)
    if not 0 < y <= 1:
        raise ValueError("0 < y <= 1 required")
    low, high = atom(q, bits)
    weights, tail = distribution(q, n)
    if low > tail:
        raise ArithmeticError("mass at infinity")
    high = min(high, tail)
    t = (1 - y * y) / (1 + y * y)
    x = 1 - t * t
    pl, ph = ln_bounds(1 / (q * y), bits)
    l, h = ln_bounds(1 + y * y, bits)
    # G_m and the amount P_m-P_infinity. The latter is nonnegative.
    g = t
    p = F(0)
    m = F(0)
    corr = F(0)
    for j, pi in enumerate(weights, 1):
        m += pi * g
        p += pi * corr
        b = beta(j) * x**j
        g += t * b
        corr += b / (2 * j)
    if not 0 <= g <= 1 or h < corr:
        raise ArithmeticError("bad kernel")
    pressure = (
        pl + (1 - tail) * l - p,
        ph + (1 - tail) * h - p + (tail - low) * (h - corr),
    )
    magnet = (m + low + (tail - low) * g, m + tail) if t else (low, high)
    return {"M": magnet, "p": pressure}


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(1, 2))
    p.add_argument("--y", type=F, default=F(2, 3))
    p.add_argument("-n", type=int, default=46)
    p.add_argument("--places", type=int, default=16)
    a = p.parse_args()
    for k, (l, h) in enclose(a.q, a.y, a.n, max(112, 4 * a.places + 32)).items():
        print(k, decimal(l, a.places, False), decimal(h, a.places, True))
