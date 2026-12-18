"""Interval checks for the dyadic identity of homogeneous scored exteriors.

All ray parameters t and b, and the final enclosures, are rational. The
integer transfer product is imported from strip_bounds. Only the final
logarithms and decimal printing need directed rounding.
"""

from __future__ import annotations

from fractions import Fraction as F
from argparse import ArgumentParser
from strip_bounds import bounds, decimal_end, half_log


def activity(t, places=25):
    """Rational lower/upper bounds for exp(-2*t), using a positive series."""
    if t < 0:
        raise ValueError("nonnegative argument required")
    if not t:
        return F(1), F(1)
    grid = 10**places
    x = F(2) * t
    total = term = F(1)
    k = 0
    while True:
        k += 1
        term *= x / k
        total += term
        if k + 2 > x:
            tail = (term * x / (k + 1)) / (1 - x / (k + 2))
            lower, upper = 1 / (total + tail), 1 / total
            if (upper - lower) * grid <= 1:
                return F(int(lower * grid), grid), F(-(-upper * grid // 1), grid)


def residual(t, b, width, bits):
    """Bounds on g_b(t) = p(bt,t)-(2b+1)t. Monotone in both activities."""
    qlo, qhi = activity(b * t)
    zlo, zhi = activity(t)
    if not (0 < qlo <= qhi < 1 and 0 < zlo <= zhi <= 1):
        raise ValueError("activity outside grid precision")
    (a, _), _ = bounds(width, qlo, zlo, bits)
    _, (_, d) = bounds(width, qhi, zhi, bits)
    return (
        F(half_log(a * qlo**2 * zlo, False, 25)),
        F(half_log(d * qhi**2 * zhi, True, 25)),
    )


def dual_residual(t, width, bits):
    """Pressure of the high-temperature code when both weights are exp(-2t)."""
    left, right = activity(t)
    result = []
    for up, v in [(False, left), (True, right)]:
        q = (1 - v) / (1 + v)
        if not 0 < q < 1:
            raise ValueError("activity outside grid precision")
        lo, hi = bounds(width, q, q, bits)
        two_p = hi[1] if up else lo[0]
        result.append(F(half_log(two_p * q**3 * (1 + v) ** 6 / 4, up, 25)))
    return tuple(result)


def show(label, lo, hi):
    print(f"{label}: [{decimal_end(lo, False, 14)}, {decimal_end(hi, True, 14)}]")


def deficit(
    b=F(1),
    s=F(2, 5),
    r=F(3, 5),
    width=7,
    bits=46,
    small=-20,
    large=4,
    verbose=False,
    dual=False,
):
    """Bound sum_j [g(2^j*s)-g(2^j*r)] - g(0)*log_2(r/s)."""
    if not (0 < s < r < 2 * s and b > 0 and small <= large):
        raise ValueError("need b>0, 0<s<r<2s, small<=large")
    if dual and b != 1:
        raise ValueError("the dual test uses equal scores only")
    factor = 2 if dual else 1
    lo = -factor * F(half_log((r / s) ** 2, True, 25))
    hi = -factor * F(half_log((r / s) ** 2, False, 25))

    def point(t):
        return dual_residual(t, width, bits) if dual else residual(t, b, width, bits)

    for j in range(small, large + 1):
        t = F(2) ** j
        a, b1 = point(t * s)
        c, d = point(t * r)
        lo += a - d
        hi += b1 - c
        if verbose:
            show(f"j={j}", a - d, b1 - c)
    # Disjoint log intervals. The two codes have one and two bits per spin.
    cold = factor * activity(s * F(2) ** (large + 1))[1]
    hot = (2 * b + 1) * (r - s) * F(2) ** small
    if verbose:
        show("with finite sum only", lo, hi)
        show("hot tail", F(0), hot)
        show("cold tail", F(0), cold)
    return lo, hi + hot + cold


def spin_sum(s, small=-36, large=5):
    """Bound sum_j 2^j s sech^2(2^j s) for the small-b test."""
    lo, hi = F(0), F(0)
    for j in range(small, large + 1):
        t = s * F(2) ** j
        a, b = activity(t)
        lo += 4 * t * a / (1 + a) ** 2
        hi += 4 * t * b / (1 + b) ** 2
    t = s * F(2) ** (large + 1)
    e = activity(t)[1]
    assert 2 * e < 1
    return lo, hi + s * F(2) ** small + 4 * t * e / (1 - 2 * e)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--width", type=int, default=7)
    p.add_argument("--bits", type=int, default=46)
    p.add_argument("--verbose", action="store_true")
    p.add_argument("--dual", action="store_true")
    args = p.parse_args()
    lo, hi = deficit(
        width=args.width, bits=args.bits, verbose=args.verbose, dual=args.dual
    )
    show(("dual" if args.dual else "spin") + ", s=2/5, r=3/5, dyadic defect", lo, hi)
    l1, h1 = spin_sum(F(5, 4))
    l2, h2 = spin_sum(F(7, 4))
    show("b=0, s=5/4, r=7/4, first derivative", -2 * (h1 - l2), -2 * (l1 - h2))
