"""Numerical approximations of the dyadic pressure bounds. No interval rounding."""

import math
import mpmath as mp


def spectral_top(K, H):
    """Numerical quadrature, no interval rounding. H may be negative."""
    K, H = mp.mpf(K), abs(mp.mpf(H))
    q2 = mp.exp(-4 * K)
    x = 2 * mp.sqrt(q2 * (1 - q2)) / mp.cosh(H)

    # Average log(1 - x*(cos kx + cos ky)/2); integrate ky analytically.
    def integrand(t):
        a = 1 - x * mp.cos(t) / 2
        return mp.log((a + mp.sqrt(max(a * a - x * x / 4, 0))) / 2)

    return 2 * K + mp.log(2 * mp.cosh(H)) + mp.quad(integrand, [0, mp.pi]) / mp.pi


def first_anchor(K, b, c):
    """Schur function at zero for the merge of two congruent faces."""
    q2 = mp.exp(-4 * K)
    return (1 - q2) ** (b + c) * (q2 ** (b + c - 2) if min(b, c) > 1 else 1)


def penalty_range(K, H, b, c):
    z = mp.exp(-2 * abs(H))
    a = first_anchor(K, b, c)
    lower = max(0, (a - z) / (1 - a * z))
    upper = (a + z) / (1 + a * z)

    def penalty(t):
        x = z ** (b + c - 1) * t
        return mp.log1p(2 * x / (1 + x * x))

    return penalty(lower), penalty(upper)


def bounds(K, H, depth=8, top=None):
    """depth full horizontal/vertical pairs; the tail is included."""
    K, H = mp.mpf(K), abs(mp.mpf(H))
    if top is None:
        top = spectral_top(K, H)
    lo = hi = top
    for j in range(depth):
        b = 1 << j
        for c in (b, 2 * b):
            l, h = penalty_range(K, H, b, c)
            lo -= h / (2 * b * c)
            hi -= l / (2 * b * c)
    tail = 2 * mp.exp(-2 * H * ((2 << depth) - 1)) / 4**depth
    return lo - tail, hi


def reference():
    from cylinder_check import spectrum

    with mp.workdps(36):
        for K, H in (
            (mp.log(2) / 2, mp.log(2) / 2),
            (0.44, 0.1),
            (0.5, 1.0),
            (0.5, 2.0),
            (1.0, 0.5),
            (0.1, 1.0),
        ):
            top = spectral_top(K, H)
            lo, hi = bounds(K, H, top=top)
            cyl = spectrum(12, float(K), float(H))[0]
            print(
                "K H top lower cylinder12 upper",
                *(mp.nstr(x, 12) for x in (K, H, top, lo, cyl, hi)),
            )


if __name__ == "__main__":
    reference()
