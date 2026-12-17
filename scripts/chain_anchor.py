"""One positive chain average matching both exact zero-field data and 46 high-field orders.
Bounds use analytic Hermite remainder estimates, without any assumption on the signs
of the high-field coefficients. All intervals use rational arithmetic.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
from pressure_inverse import series_table, evalpoly
from contour_tail import finite, coarse, area_counts, CUTOFF
from contour_response import magnet0, intersect
from inverse_zero import zero_field
from intervals import decimal, ln_bounds


def weight(r, m):
    # Sum_{k>=0} w(k)^2 x^k for w=1+2k or k(k-1).
    x = r ** (-2)
    a = (1 + 6 * x + x * x) / (1 - x) ** 3
    b = 4 * x**2 * (1 + 4 * x + x * x) / (1 - x) ** 5
    z = [
        F(1 + isqrt((v.numerator << 320) // v.denominator), 1 << 160) / r**m
        for v in (a, b)
    ]
    return z + [F(0), F(0)]


@lru_cache(None)
def results():
    rows = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "contour_tail.json").read_text(
            "utf8"
        )
    )
    if sorted(F(row["q"]) for row in rows) != [F(1, 10), F(1, 5), F(1, 4)]:
        raise ArithmeticError("temperatures")
    c = area_counts(CUTOFF)
    ans = {}
    for row in rows:
        q, T, T2, s = [F(row[k]) for k in ("q", "T", "T2", "s")]
        a = finite(c, q, T, row["radii"], 47, weight)
        b = coarse(q, T2, s, square=True)
        A, D = a[0] + 2 * b[1], a[1] + b[2]
        ans[q] = A, D
    if 48**3 * 256 * ans[F(1, 4)][0] >= F("0.1844"):
        raise ArithmeticError("chain positivity")
    return ans


def envelope(q):
    q = F(q)
    if not 0 < q <= F(1, 4):
        raise ValueError("0<q<=1/4 required")
    D = min(w[1] * (q / v) ** 4 for v, w in results().items() if q <= v)
    z = D * (1 + q**4) ** 2 / q**4
    return D, z


def coefficients(q, bits=175):
    q = F(q)
    if not 0 < q <= F(1, 4):
        raise ValueError("0<q<=1/4 required")
    jl, jh = zero_field(q * q, 8192, bits + 20)
    fl = ln_bounds(jl, bits)[0]
    fh = ln_bounds(jh, bits)[1]
    ml, mh = magnet0(q, bits)
    pressure = [evalpoly(a, q * q) / j for j, a in enumerate(series_table()[1:47], 1)]
    if len(pressure) != 46:
        raise ArithmeticError("missing power")
    u, v = fl - sum(pressure), fh - sum(pressure)
    b = sum(j * r for j, r in enumerate(pressure, 1))
    g, h = (1 - mh) / 2 - b, (1 - ml) / 2 - b
    a = [(r, r) for r in pressure]
    a.extend([(48 * u - h, 48 * v - g), (g - 47 * v, h - 47 * u)])
    return a


def solve(q, y, bits=165):
    q, y = F(q), F(y)
    if bits < 16:
        raise ValueError("at least sixteen bits required")
    if not 0 < y <= 1:
        raise ValueError("0<y<=1 required")
    if y < 1:
        bits += max(
            0, 2 * ((1 - y).denominator.bit_length() - (1 - y).numerator.bit_length())
        )
    x = y * y
    m = 47
    D, _ = envelope(q)
    p = coefficients(q, bits)

    def total(k):
        return tuple(
            sum(r[i] * x**j * j**k for j, r in enumerate(p, 1)) for i in (0, 1)
        )

    w = 1 - x
    ep = D * x**m * w * w / 2
    em = D * x**m * w * (m * w + 2 * x)
    ec = 4 * D * x**m * (m * m * w * w / 2 + (2 * m + 1) * x * w + x * x)
    pl, ph = ln_bounds(1 / (q * y), bits)
    a, b = total(0)
    l, r = total(1)
    c, d = total(2)
    ml, mh = magnet0(q, bits)
    M = intersect((1 - 2 * r - em, 1 - 2 * l + em), (ml, F(1)))
    if y == 1:
        M = intersect(M, (ml, mh))
    return dict(p=(pl + a - ep, ph + b + ep), M=M, chi=(4 * c - ec, 4 * d + ec))


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, nargs="+", default=[F(1, 4), F(1, 5), F(1, 10)])
    p.add_argument("--y", type=F, default=F(999999, 1000000))
    p.add_argument("--places", type=int, default=27)
    a = p.parse_args()
    for q in a.q:
        D, z = envelope(q)
        print(
            "q",
            q,
            "D",
            decimal(D, 32, True),
            "ratio",
            decimal(z, 29, True),
            "chi",
            decimal(3 * z / 2, 29, True),
        )
        for k, (l, h) in solve(q, a.y, max(165, 4 * a.places + 20)).items():
            print(k, decimal(l, a.places, False), decimal(h, a.places, True))
