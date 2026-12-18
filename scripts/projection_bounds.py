"""Finite three-torus expressions for comparison with the moment enclosures.

The calculation uses only integer row transfers and rational logarithm
enclosures. Inclusion of one computed interval in another is checked
separately from any analytic bound for these tori.
"""

from fractions import Fraction as F
from intervals import row_transfer, ln_bounds


def orbits(m):
    mask = (1 << m) - 1
    seen = set()
    for s in range(mask + 1):
        if s in seen:
            continue
        t = s
        length = 0
        while t not in seen:
            length += 1
            seen.add(t)
            t = ((t << 1) & mask) | (t >> (m - 1))
        yield s, length


def partition_data(m, q, X):
    """Return (reduced partition sum, magnetization) for three tori."""
    if not (
        isinstance(m, int)
        and m >= 3
        and isinstance(q, F)
        and isinstance(X, F)
        and 0 < q < 1
        and 0 < X < 1
    ):
        raise ValueError("Use m>=3 and rational 0<q,X<1.")
    axial, diagonal, denom = row_transfer(m, q, X)
    sums = [[0, 0] for _ in range(3)]
    for s, mult in orbits(m):
        start = [0] * (1 << m)
        start[s] = 1
        x = y = start
        for j in range(2 * m):
            x = axial(x)
            y = diagonal(y)
            if j + 1 == m:
                square = x[s]
        for pair, d in zip(sums, (square, x[s], y[s])):
            pair[0] += mult * d
            pair[1] += mult * d * (m - 2 * s.bit_count())
    return tuple(
        (F(z, denom**h), F(mag, m * z)) for (z, mag), h in zip(sums, (m, 2 * m, 2 * m))
    )


def bounds(m, q, X, negative=False, bits=75):
    """Return the finite comparison intervals and the individual readings."""
    (t, mt), (r, mr), (g, mg) = partition_data(m, q, X)
    assert g * t * t >= r * r and t * t >= g and t * t >= r
    N = m * m
    # exp(4N C_m) = (r^2 g/t^2)/(q^2 X)^(2N).
    ground = q * q * X
    lo, hi = ln_bounds((r * r * g / (t * t)) / ground ** (2 * N), bits)
    lo, hi = lo / (4 * N), hi / (4 * N)
    gl, gu = ln_bounds(g / ground**N, bits)
    gl, gu = gl / (2 * N), gu / (2 * N)
    mc = (2 * mr + mg - mt) / 2
    d = 2 * m - 1
    a = X**d
    z = a * X
    B = (q * q) ** (2 * m - 2) * (1 - q * q) ** (2 * m) / 2
    ep = 3 * a / (d * (1 + a))
    em = 6 * a / (1 + a) ** 2
    ep1 = 3 * z / ((d + 1) * (1 - X))
    em1 = 6 * z / (1 - X)
    # Intersect the three comparison ranges.
    pl = max(lo - ep, lo + B * a - ep1, gl - 2 * z / ((d + 1) * (1 + z)))
    pu = min(hi + ep, hi + B * a + ep1, gu)
    ml = max(F(0), mc - em, mc - 2 * d * B * a - em1, mg - 4 * z / (1 + z) ** 2)
    mu = min(F(1), mc + em, mc - 2 * d * B * a + em1, mg + 4 * z / (1 + z) ** 2)
    assert pl <= pu and ml <= mu
    return {
        "p": (pl, pu),
        "M": (-mu, -ml) if negative else (ml, mu),
        "C_m": (lo, hi),
        "g_m": (gl, gu),
    }
