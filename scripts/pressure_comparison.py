"""High-precision evaluations of explicit pressure lower bounds.

Only the separate strip computation encloses the pressure.
The independent strip bounds use directed rounding.
"""

from fractions import Fraction as Q

import mpmath as mp
from strip_bounds import bounds, half_log


def real(x):
    return mp.mpf(x.numerator) / x.denominator


def positive_root(f):
    lo, hi = mp.mpf(0), mp.mpf(1)
    for _ in range(mp.mp.prec + 4):
        y = (lo + hi) / 2
        if f(y) > y:
            lo = y
        else:
            hi = y
    return (lo + hi) / 2


def even_pressure(r):
    """Onsager expansion in u, plus occupation of one edge."""
    if not 0 <= r < mp.sqrt(2) - 1:
        raise ValueError("series uses the high-temperature branch")
    u = 4 * r * (1 - r * r) / (1 + r * r) ** 2
    a = mp.mpf(1)
    s = v = mp.mpf(0)
    j = 0
    while a > mp.eps * (1 - u * u):
        j += 1
        a *= (u * (2 * j - 1) / (2 * j)) ** 2
        s += a / j
        v += a
    der = 1 - 2 * r * r / (1 - r * r) - 4 * r * r / (1 + r * r)
    return mp.log1p(r * r) - s / 4, r * r / (1 + r * r) - der * v / 4


def paired_patch(k, m):
    """Gain in the fixed-m integral from both paths around one edge."""
    x = mp.atanh(m) + 2 * k
    den = 2 * mp.exp(k) * mp.cosh(2 * x) + mp.exp(k) + mp.exp(-3 * k)
    delta = mp.log1p((2 * mp.sinh(2 * k)) ** 3 / den**2) / 2

    def c(s):
        return 1 - 2 * (1 - m * m) / (1 + mp.sqrt(m * m + mp.exp(4 * s) * (1 - m * m)))

    return 2 * (c(k + delta) - c(k))


def predictions(q, z):
    k, h = -mp.log(real(q)) / 2, -mp.log(real(z)) / 2
    t = mp.tanh(k)
    mean = positive_root(lambda m: mp.tanh(h + 4 * k * m))
    speed = 4 * mean
    mf = mp.log(2 * mp.cosh(h + k * speed)) - k * speed**2 / 8

    def integ(a):
        v = speed**2 / 2 - a
        return mp.exp(-a * k) * (-mp.expm1(-v * k) / v if v else k)

    lifted = mf + mp.log1p(32 * mp.exp(-4 * mf) * (integ(4) - integ(8))) / 4
    x = positive_root(lambda m: mp.tanh(h + 3 * mp.atanh(t * m)))
    m = mp.tanh(h + 4 * mp.atanh(t * x))
    r = t * (1 - x * x) / (1 - t * t * x * x)
    a2 = 4 * m * m / (1 - m * m)
    bethe = (
        2 * mp.log(mp.cosh(k))
        + mp.log(mp.exp(h) * (1 + t * x) ** 4 + mp.exp(-h) * (1 - t * x) ** 4)
        - 2 * mp.log1p(t * x * x)
    )
    patch = bethe + mp.quad(lambda s: paired_patch(s, m), [0, k])
    even, theta = even_pressure(r)
    u = a2 * r**7 * (1 - theta) ** 17
    v = a2 * r**8 * (1 - theta) ** 20
    product = (1 + u) ** 12 * (1 + v) ** 14
    extra = 2 * mp.log1p(u / product**6) + 2 * mp.log1p(v / product**7)
    return dict(
        mf=mf,
        lifted=lifted,
        bethe=bethe,
        patch=patch,
        even=bethe + even,
        branched=bethe + even + extra,
        extra=extra,
    )


examples = (
    (Q(1, 2), Q(1, 2)),
    (Q(4, 5), Q(4, 5)),
    (Q(3, 4), Q(1, 3)),
    (Q(2, 5), Q(49, 50)),
    (Q(1, 4), Q(1, 2)),
    (Q(4, 5), Q(1, 16)),
)

if __name__ == "__main__":
    with mp.workdps(42):
        print("q z mf lifted bethe patch even branched extra strip_lo strip_hi")
        for q, z in examples:
            pred = predictions(q, z)
            (lo, _), (_, hi) = bounds(7, q, z)
            print(
                q,
                z,
                *(mp.nstr(x, 15) for x in pred.values()),
                half_log(lo, False, 16),
                half_log(hi, True, 16),
            )
