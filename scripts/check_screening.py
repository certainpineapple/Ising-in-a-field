"""Reproduce the amplitude certificate, box ratios and numerical screening examples."""

import json
import sys
from fractions import Fraction as F
from math import factorial
from pathlib import Path

import mpmath as mp

from amplitude_bounds import (
    amplitude_powers,
    correlation_constant,
    lower_integral,
    upper_integral,
)
from rational_functions import small_log
from screening import continuum_bound, mag_direct, moments, zero_histogram

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "screening.json"


def down(x, digits):
    return (x * 10**digits) // 1


def up(x, digits):
    return -down(-x, digits)


def certificate():
    n = 1 << 16
    a, b = correlation_constant()
    low, high = amplitude_powers(n)
    j, i = lower_integral(n), upper_integral(n)
    cert = dict(
        panels=n,
        denominator=10**18,
        A=[down(a, 18), up(b, 18)],
        J_lower=down(j, 18),
        I_upper=up(i, 18),
        J_lower_exact=str(j),
        I_upper_exact=str(i),
        B_power_15=[down(low, 18), up(high, 18)],
    )
    assert F(cert["B_power_15"][0], 10**18) > F(9527, 10000) ** 15
    assert F(cert["B_power_15"][1], 10**18) < F(10913, 10000) ** 15
    return cert


def box(radius, order):
    # q = exp(-2K) = exp(-2H) = 1/2. Use an interval for H in the finite series.
    q = F(1, 2)
    free, plus = (zero_histogram(radius, q, wired) for wired in (False, True))
    actual, pinned = mag_direct(free, q), mag_direct(plus, q)
    l, r = small_log(F(2), 100)
    l, r = F(down(l / 2, 90), 10**90), F(up(r / 2, 90), 10**90)
    coeff = list(moments(free, order))

    def weighted(field, index):
        # Evaluate over a single denominator order! times field.denominator**order.
        a, b = field.numerator, field.denominator
        return F(
            sum(
                c[index] * a**k * b ** (order - k) * (factorial(order) // factorial(k))
                for k, c in enumerate(coeff)
            ),
            factorial(order) * b**order,
        )

    lo, hi = weighted(l, 1) / weighted(r, 0), weighted(r, 1) / weighted(l, 0)
    error = sorted((abs(actual - lo), abs(actual - hi)))
    if lo <= actual <= hi:
        error[0] = 0
    assert 0 < actual < pinned < 1
    assert up(error[1], 70) - down(error[0], 70) <= 2
    return dict(
        radius=radius,
        order=order,
        free=str(actual),
        plus=str(pinned),
        truncated_times_10_70=[down(lo, 70), up(hi, 70)],
        box_error_times_10_70=[down(error[0], 70), up(error[1], 70)],
    )


def numerical():
    with mp.workdps(76):
        return [
            dict(
                L=L,
                disk=disk,
                exponent=mp.nstr(e, 23),
                estimate=mp.nstr(y, 23),
            )
            for L in [1, 10, 100, 1000, 10**5, 10**7, 10**8]
            for disk in [False, True]
            for e, y in [continuum_bound(L, disk)]
        ]


def main():
    data = dict(
        amplitude=certificate(),
        boxes=[box(r, d) for r, d in enumerate((58, 66, 78, 94), 1)],
        approximate_screening=numerical(),
    )
    if "--write" in sys.argv:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    saved = json.loads(REPORT.read_text(encoding="utf8"))
    with mp.workdps(45):
        for a, b in zip(
            data["approximate_screening"], saved["approximate_screening"], strict=True
        ):
            for key in ("exponent", "estimate"):
                assert abs(mp.mpf(a.pop(key)) / mp.mpf(b.pop(key)) - 1) < mp.mpf(
                    "1e-18"
                )
    assert data == saved
    print(
        "Amplitude powers, 4 rational box intervals and 14 numerical screening rows matched"
    )


if __name__ == "__main__":
    main()
