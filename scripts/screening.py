"""Zero-field moments, finite box comparisons and scaling-limit error constants.

The small-box reference uses integer spin counts at zero field. The packed
polynomial variable records negative spins. Other evaluations use mpmath.
See the finite boundary and zero-field moment estimates in the manuscript.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from itertools import combinations

import mpmath as mp


@lru_cache(maxsize=8)
def zero_histogram(radius, q, plus=False):
    """Zero-field weight of each (negative count, central spin) on Q_radius.

    q=exp(-2K) rational. Coefficients share an integer normalization.
    Returns two tuples for the center + and -, in increasing negative count.
    """
    if not (0 < q <= 1 and radius >= 0):
        raise ValueError("use 0<q<=1 and a nonnegative integer radius")
    a, b = q.numerator, q.denominator
    w = 2 * radius + 1
    n = w * w
    edges = 2 * w * (w - 1) + 4 * w * int(plus)
    bits = n + (b**edges).bit_length() + 1
    mask = (1 << bits) - 1

    def pack(sign):
        dp = [1] + [0] * ((1 << w) - 1)
        for row in range(w):
            for col in range(w):
                bit = 1 << col
                k = int(plus) * (
                    (row == 0) + (row == w - 1) + (col == 0) + (col == w - 1)
                )
                pin = row == col == radius
                for base in range(0, len(dp), 2 * bit):
                    for j in range(base, base + bit):
                        u, v = dp[j], dp[j + bit]
                        if row:
                            u, v = b * u + a * v, a * u + b * v
                        else:
                            u = v = u + v
                        if col:
                            if j & (bit >> 1):
                                u, v = a * u, b * v
                            else:
                                u, v = b * u, a * v
                        dp[j] = 0 if pin and sign == -1 else u * b**k
                        dp[j + bit] = 0 if pin and sign == 1 else (v * a**k) << bits
        out = sum(dp)
        result = tuple((out >> (j * bits)) & mask for j in range(n + 1))
        assert out >> ((n + 1) * bits) == 0
        return result

    return pack(1), pack(-1)


def mag_direct(hist, z):
    """Exact check with rational z=exp(-2H)."""
    a, b = (sum(w * z**j for j, w in enumerate(data)) for data in hist)
    return (a - b) / (a + b)


def moments(hist, order):
    """Both zero-field moment numerators. Negative counts can include repeats."""
    if order < 0:
        raise ValueError("nonnegative order required")
    a, b = hist
    n = len(a) - 1
    for k in range(order + 1):
        u = sum((n - 2 * j) ** k * (v + w) for j, (v, w) in enumerate(zip(a, b)))
        v = sum((n - 2 * j) ** k * (v - w) for j, (v, w) in enumerate(zip(a, b)))
        assert min(u, v) >= 0
        yield u, v


def mag_truncated(hist, h, order):
    """Exact for rational h (not z). mp.mpf gives a numerical approximation."""
    a = b = 0
    for k, (u, v) in enumerate(moments(hist, order)):
        t = h**k / factorial(k)
        a += u * t
        b += v * t
    return b / a


def tail_probability(n, order, h, upper=1):
    """Relative denominator tail bound using the 2h tilt."""
    return mp.exp(mp.mpf(n) * h * upper - (order + 1) * mp.log(2))


@lru_cache(maxsize=8)
def constants(dps):
    with mp.workdps(dps):
        a = 2 ** (mp.mpf(5) / 24) * mp.exp(3 * mp.diff(mp.zeta, -1))
        p = 2 ** mp.mpf(".25") * mp.sqrt(a)
        q = 8 * mp.pi * a * 2 ** mp.mpf(".875") / 7
        return a, p, q


@lru_cache(maxsize=8)
def disk_slope(dps):
    with mp.workdps(dps):
        p = constants(dps)[1]

        def integrand(r):
            return (
                r ** mp.mpf(".75")
                * (1 - r) ** mp.mpf("1.875")
                / (
                    mp.sqrt(2)
                    * (1 + r) ** mp.mpf(".125")
                    * (1 + mp.sqrt(r)) ** 2
                    * (mp.sqrt(1 + r) + mp.sqrt(2) * r ** mp.mpf(".25"))
                )
            )

        return 2 * mp.pi * p * p * mp.quad(integrand, [0, 1])


def continuum_bound(L, disk=False):
    """Evaluate the screening exponent and prefactor numerically."""
    L = mp.mpf(L)
    if L <= 0:
        raise ValueError("use positive L")
    a, p, q = constants(mp.mp.dps)
    if disk:
        q = disk_slope(mp.mp.dps)
    loss = p * p * ((4 / L) ** mp.mpf(".25") + (64 / L) ** mp.mpf(".25"))
    lam0 = p / (14 * q) * (4 / L) ** mp.mpf("1.875")

    def integrand(lam):
        t = L / 4 if lam <= lam0 else (p / (14 * q * lam)) ** (mp.mpf(8) / 15)
        m = p * t ** (-mp.mpf(".125")) + lam * q * t ** mp.mpf("1.75")
        return lam / (m * m + loss) ** 11

    cuts = [0, lam0, 1] if lam0 < 1 else [0, 1]
    exponent = (mp.sqrt(50) - 1) * L * a**12 / 66 * mp.quad(integrand, cuts)
    return exponent, p * L ** (-mp.mpf(".125")) * mp.exp(-exponent)


def disk_spin(points, radius):
    """Continuum critical plus disk formula used before the infinite-radius limit."""
    points = tuple(map(mp.mpc, points))
    n = len(points)
    t = mp.mpf(radius)
    if t <= 0 or any(abs(x) >= t for x in points) or len(set(points)) < n:
        raise ValueError("distinct points strictly inside a positive-radius disk")
    factor = mp.sqrt(constants(mp.mp.dps)[0]) ** n
    for x in points:
        factor *= (t * (1 - abs(x / t) ** 2)) ** (-mp.mpf(".125"))
    from itertools import product

    total = mp.mpf(0)
    for e in product((-1, 1), repeat=n):
        term = 1
        for i, x in enumerate(points):
            for j, y in enumerate(points[:i]):
                z = mp.sqrt(abs(t * (x - y) / (t**2 - x * y.conjugate())))
                term *= z if e[i] == e[j] else 1 / z
        total += term
    return factor * mp.sqrt(total / mp.sqrt(2) ** n)


def pressure_increment(h, stages, magnetization):
    """Numerical dyadic quadrature. Supply an evaluator accepting mp.mpf fields."""
    if stages < 1 or h <= 0:
        raise ValueError("use positive field and at least one stage")
    x, w = mp.gauss_quadrature(stages, "legendre")
    return mp.fsum(
        (h / 2 ** (l + 1)) * w[i] * magnetization(h * (3 + x[i]) / 2 ** (l + 1))
        for l in range(1, stages + 1)
        for i in range(stages)
    )


def plane_spin(points):
    """Continuum critical spin correlation for distinct complex coordinates."""
    n = len(points)
    if n % 2:
        return mp.mpf(0)
    points = tuple(map(mp.mpc, points))
    if len(set(points)) < n:
        raise ValueError("coincident continuum coordinates")
    weights = 0
    for pos in combinations(range(n), n // 2):
        term = 1
        for i in range(n):
            for j in range(i):
                d = mp.sqrt(abs(points[i] - points[j]))
                term *= d if (i in pos) == (j in pos) else 1 / d
        weights += term
    return constants(mp.mp.dps)[0] ** (n // 2) * mp.sqrt(weights / (2 ** (n // 2)))


if __name__ == "__main__":
    mp.mp.dps = 76
    q = z = F(1, 2)
    h = mp.log(2) / 2
    for r in (1, 2, 3, 4):
        free, plus = (zero_histogram(r, q, wired) for wired in (False, True))
        n = (2 * r + 1) ** 2
        order = int(mp.ceil((n * h + 16 * mp.log(10)) / mp.log(2)))
        estimate = mag_truncated(free, h, order)
        actual, high = mag_direct(free, z), mag_direct(plus, z)
        err = abs(estimate - mp.mpf(actual.numerator) / actual.denominator)
        print(
            "R, order, m_free, m_plus, moment error:",
            r,
            order,
            mp.nstr(estimate, 15),
            float(high),
            mp.nstr(err, 5),
        )
    print("L, original exponent and amplitude error bound, same with disk slope")
    for L in (1, 10, 100, 1000, 10**5, 10**7, 10**8):
        print(
            L,
            *(
                mp.nstr(x, 9)
                for disk in (False, True)
                for x in continuum_bound(L, disk=disk)
            ),
        )
