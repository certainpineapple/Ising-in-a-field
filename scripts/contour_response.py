"""Uniform low-temperature intervals for pressure, magnetization and two derivatives.
Inputs q=exp(-2K) <= 1/4 and y=exp(-|H|). At y=1 take right limits.
Only exact arithmetic.
"""

from fractions import Fraction as F
from pressure_inverse import evalpoly, series_table
from intervals import ln_bounds, decimal
from inverse_zero import zero_field
from inverse_bounds import sqrt_down
from contour_tail import bounds


def intersect(*pairs):
    a, b = max(x for x, y in pairs), min(y for x, y in pairs)
    if a > b:
        raise ArithmeticError("empty interval")
    return a, b


def magnet0(q, bits):
    a = b = 1 - (2 * q / (1 - q * q)) ** 4
    for _ in range(3):
        a = sqrt_down(a, bits)
        b = sqrt_down(b, bits) + F(1, 1 << bits)
    return a, b


def uniform(q, bits=135):
    q = F(q)
    if not 0 < q <= F(1, 4):
        raise ValueError("range 0 < q <= 1/4")
    if bits < 8:
        raise ValueError("at least eight bits for a positive magnetization bound")
    s = [
        min(t[i] * (q / v) ** 4 for v, t in bounds().items() if q <= v)
        for i in range(4)
    ]
    ml, mh = magnet0(q, bits)
    z = (1 + q**4) ** 2 / q**4
    return s, dict(M=2 * s[1] / ml, chi=s[2] * z, curvature=s[3] * z / ml)


def solve(q, y, bits=150):
    q, y = F(q), F(y)
    if not 0 < y <= 1:
        raise ValueError("range 0 < y <= 1")
    if y < 1:
        bits += max(
            0, 2 * ((1 - y).denominator.bit_length() - (1 - y).numerator.bit_length())
        )
    (s0, s1, s2, s3), _ = uniform(q, bits)
    ml, mh = magnet0(q, bits)
    x = y * y
    l, h = (F(0), F(0)) if y == 1 else ln_bounds(1 / y, bits)
    a = [F(0)] + [evalpoly(r, q * q) for r in series_table()[1:47]]
    if len(a) != 47:
        raise ArithmeticError("incomplete data")
    p = m = c = b = u = v = w = F(0)
    for j, r in enumerate(a[1:], 1):
        z = r * x**j
        p += z / j
        m += z
        c += j * z
        b += j * j * z
        u += r - z
        v += (r - z) / j
        w += r
    M = 1 - 2 * m
    c1 = 2 * s1 * x**47
    dm = 2 * s2 * (1 - x)
    pair = intersect((M - c1, M + c1), (ml + 2 * u - dm, mh + 2 * u + dm), (ml, F(1)))
    z1 = 4 * s2 * x**47
    z2 = 8 * s3 * x**47
    chi = (max(4 * c - z1, 1 - pair[1] ** 2), 4 * c + z1)
    neg = (max(8 * b - z2, 2 * pair[0] * (1 - pair[1] ** 2)), 8 * b + z2)
    if chi[0] > chi[1] or neg[0] > neg[1]:
        raise ArithmeticError("response interval")
    # Intersect the integrated response estimate with the positive-field one.
    a1, a2 = sorted((2 * w * l, 2 * w * h))
    de = min(2 * s2 * h * h, 2 * s1 * h)
    excess = intersect((a1 - v - de, a2 - v + de), (F(0), h * (pair[1] - ml)))
    corr = intersect(
        (2 * u - dm, 2 * u + dm), (pair[0] - mh, pair[1] - ml), (F(0), 1 - ml)
    )
    J0, J1 = zero_field(q * q, 8192, bits + 20)
    L = ln_bounds(J0 / q, bits)[0]
    U = ln_bounds(J1 / q, bits)[1]
    t, r = ln_bounds(1 / (q * y), bits)
    z0 = s0 * x**47
    dp = intersect(
        (ml * l + excess[0], mh * h + excess[1]), (t + p - z0 - U, r + p + z0 - L)
    )
    P = intersect((L + dp[0], U + dp[1]), (t + p - z0, r + p + z0))
    return dict(
        p=P, dp=dp, M=pair, chi=chi, minus_M2=neg, M_minus_M0=corr, dp_minus_M0h=excess
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, nargs="+", default=[F(1, 4), F(1, 5), F(1, 10)])
    p.add_argument("--y", type=F, default=F(999999, 1000000))
    p.add_argument("--places", type=int, default=24)
    a = p.parse_args()
    for q in a.q:
        print("q", q, "y", a.y)
        print(
            "uniform relative upper bounds",
            *(k + " " + decimal(v, 29, True) for k, v in uniform(q)[1].items()),
        )
        for k, (l, h) in solve(q, a.y, max(150, 4 * a.places + 20)).items():
            print(k, decimal(l, a.places, False), decimal(h, a.places, True))
