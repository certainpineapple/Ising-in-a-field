"""Exact trace diagnostics for the field derivative of two pressure errors."""

from fractions import Fraction as F
from functools import lru_cache
from intervals import ln_bounds, decimal
from five_tori import traces, weights


@lru_cache(None)
def systems(m, q, X):
    return traces(m, q, X)


def linear_log(m, data, coef, bits):
    low, high, mag = F(), F(), F()
    for key, h in coef.items():
        z, s = data[key]
        a, b = ln_bounds(z, bits)
        w = F(h, m * m * int(key[-1]))
        low += w * (a if h >= 0 else b)
        high += w * (b if h >= 0 else a)
        mag += h * s
    return low, high, mag


def compare(m, q, X, diagonal=False, larger=None, bits=190):
    """Return delta pressure interval, minus delta magnetization and slope.
    The thermodynamic prediction applies for a fixed larger-to-smaller ratio >1.
    """
    if larger is None:
        larger = 2 * m
    assert larger > m >= 3
    coeff = weights if diagonal else {"R1": -F(1, 2), "R2": 1, "D2": F(1, 2)}
    a, b, M = linear_log(m, systems(m, q, X), coeff, bits)
    c, d, N = linear_log(larger, systems(larger, q, X), coeff, bits)
    lo, hi = c - b, d - a
    if lo <= 0 <= hi:
        raise ArithmeticError(
            "Interval includes zero. Increase bits or check the width."
        )
    r = sorted([(M - N) / (m * x) for x in (lo, hi)])
    return (lo, hi), M - N, tuple(r)


def rank_slope(m, q, X, diagonal=False):
    """Return probability and its minus log derivative per unit m using two widths."""
    s = systems(m, q, X)
    t = systems(2 * m, q, X)
    if diagonal:
        (a, ma), (b, mb), (c, mc), (d, md) = s["D2"], s["D4"], t["R1"], t["D2"]
        N = 2 * m * m
    else:
        (a, ma), (b, mb), (c, mc), (d, md) = s["R1"], s["R2"], s["D2"], t["R1"]
        N = m * m
    p, g, f = b**2 / a**4, c**2 / a**4, d / a**4
    r = 1 - 2 * p - g + 2 * f
    assert 0 < r <= 1
    deriv = 4 * N * (-2 * p * (mb - ma) - g * (mc - ma) + 2 * f * (md - ma))
    return r, -deriv / (m * r)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--q", type=F, default=F(1, 2))
    parser.add_argument("--X", type=F, default=F(1, 3))
    parser.add_argument("--width", nargs="+", type=int, default=[3, 4, 5])
    parser.add_argument("--bits", type=int, default=190)
    a = parser.parse_args()
    for m in a.width:
        for diag in (False, True):
            (l, h), v, (b, c) = compare(m, a.q, a.X, diag, bits=a.bits)
            r, x = rank_slope(m, a.q, a.X, diag)
            print(
                "J" if diag else "C",
                m,
                "dp",
                float(l),
                float(h),
                "dM",
                float(v),
                "slope",
                decimal(b, 8, False),
                decimal(c, 8, True),
                "rank slope",
                decimal(x, 8, False),
                decimal(x, 8, True),
                flush=True,
            )
