"""Outward bounds for the critical magnetic amplitude. Pure integer/rational proof.

The bounds use a row susceptibility estimate and a disk covariance integral.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial


@lru_cache(maxsize=1)
def correlation_constant():
    """An interval for A=2^(5/24) exp(3 zeta'(-1)) via Euler--Maclaurin."""
    n = 256

    def log_part(a, b):
        # log((b+a)/(b-a)), 0 <= a/b <= 1/3
        assert 0 <= 3 * a <= b
        t = F(a, b)
        lo = 2 * sum(t ** (2 * k + 1) / (2 * k + 1) for k in range(24))
        return lo, lo + 2 * t**49 / (49 * (1 - t * t))

    l2, u2 = log_part(1, 3)
    lo = hi = -F(n * n, 4) + F(1, 12)
    for j in range(1, n + 1):
        k = j.bit_length() - 1
        a, b = log_part(j - (1 << k), j + (1 << k))
        a, b = a + k * l2, b + k * u2
        coeff = -j if j < n else F(n * n - n, 2) + F(1, 12)
        lo += min(a * coeff, b * coeff)
        hi += max(a * coeff, b * coeff)
    # Explicit B_4 term is 1/(720 n^2). Remainder after differentiation
    # has absolute value at most the same quantity.
    hi += F(2, 720 * n * n)
    lo, hi = F(5, 24) * l2 + 3 * lo, F(5, 24) * u2 + 3 * hi
    assert -1 < lo < hi < 0
    # Keep the alternating exponential calculation small.
    lo = F((10**24 * lo) // 1, 10**24)
    hi = F(-((-(10**24) * hi) // 1), 10**24)
    return (
        sum(lo**k / factorial(k) for k in range(24)),
        sum(hi**k / factorial(k) for k in range(25)),
    )


SCALE = 1 << 44


def sqrt_floor(x):
    return isqrt(x * SCALE)


def fourth_root_floor(x):
    return isqrt(isqrt(x * SCALE**3))


def eighth_root_floor(x):
    return isqrt(isqrt(isqrt(x * SCALE**7)))


def lower_integral(n):
    """Right endpoint sum under [(t^2+y^2)^(-1/8)-1]_+ for t=3/8."""
    assert n > 0 and SCALE % (n * n) == 0
    total = 0
    for i in range(1, n + 1):
        x = 9 * SCALE // 64 + i * i * (SCALE // (n * n))
        root_hi = eighth_root_floor(x) + 1
        total += max(0, SCALE * SCALE // root_hi - SCALE)
    return F(total, n * SCALE)


def upper_integral(n):
    """Positive factor bounds for the disk integral, including both endpoints."""
    assert n > 0 and SCALE % n == 0
    total = 0
    rt2 = sqrt_floor(2 * SCALE)
    for i in range(n):
        l, h = i * (SCALE // n), (i + 1) * (SCALE // n)
        # r^(3/4) (1-r)^(15/8)
        num = (fourth_root_floor(h) + 1) ** 3 * (eighth_root_floor(SCALE - l) + 1) ** 15
        # sqrt(2) (1+r)^(1/8) (1+sqrt(r))^2
        # times [sqrt(1+r)+sqrt(2) r^(1/4)]
        den = (
            rt2
            * eighth_root_floor(SCALE + l)
            * (SCALE + sqrt_floor(l)) ** 2
            * (SCALE * sqrt_floor(SCALE + l) + rt2 * fourth_root_floor(l))
        )
        # num has scale^18, den scale^6. Round the integrand upward.
        total += num // (den * SCALE**11) + 1
    return F(total, n * SCALE)


def amplitude_powers(n=1 << 15):
    """Return rational lower and upper bounds on B^15."""
    la, ua = correlation_constant()
    e_lo = sum(F(1, factorial(j)) for j in range(15))

    # Archimedes' constant is below 355/113 (also checked by Machin's identity).
    def atan(k, m):
        return sum(F((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(m))

    pi_hi = 16 * atan(5, 9) - 4 * atan(239, 4)
    assert pi_hi < F(355, 113)
    t = F(3, 8)
    lo = 60 * e_lo * t * la**8 * lower_integral(n)
    hi = F(15, 14) ** 15 * 448 * pi_hi * ua**8 * upper_integral(n)
    return lo, hi


if __name__ == "__main__":
    print("A interval (decimal approximations):", *map(float, correlation_constant()))
    for n in (1 << 13, 1 << 15, 1 << 16):
        lo, hi = amplitude_powers(n)
        print(
            "panels, B limits (display only):",
            n,
            float(lo) ** (1 / 15),
            float(hi) ** (1 / 15),
        )
    assert lo > F(9527, 10000) ** 15
    assert hi < F(10913, 10000) ** 15
    print("Rational comparisons passed: 0.9527 < B < 1.0913")
