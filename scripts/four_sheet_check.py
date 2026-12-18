"""Replica projections and rational partition sums.
Only the standard library is needed.
"""

from fractions import Fraction as F
from projection_bounds import orbits, row_transfer, partition_data, ln_bounds


def integer_square(n, q, X):
    step, _, den = row_transfer(n, q, X)
    total = 0
    for s, w in orbits(n):
        v = [int(i == s) for i in range(1 << n)]
        for _ in range(n):
            v = step(v)
        total += w * v[s]
    return F(total, den**n)


def lift_ratios(m, q, X):
    (t, _), (r, _), (g, _) = partition_data(m, q, X)
    u = integer_square(2 * m, q, X)
    a, b, c = r * r / t**4, g * g / t**4, u / t**4
    rank2 = 1 - 2 * a - b + 2 * c
    v = (1 - 2 * r / t**2 + g / t**2) / 4
    w = (1 - u / g**2) / 2
    return dict(a=a, b=b, c=c, rank2=rank2, v=v, w=w)


def lower(m, q, X, bits=100):
    """Three traces and the disk estimate. Returns None if the argument of log is nonpositive."""
    (t, _), (r, _), (g, _) = partition_data(m, q, X)
    N = m * m
    F0 = ((2 * r * r + g * g) / t**4 - 1) / 2
    if F0 <= 0:
        return None
    v = (t**4 * F0) / (q * q * X) ** (2 * N)
    return ln_bounds(v, bits)[0] / (4 * N) - X ** (2 * m) / (m * (1 + X ** (2 * m)))


def ratio_interval(d, bits=100):
    """Exact outward enclosure of 8m^2*(t_{2m}-C_m)/R_m, without knowing p."""
    al, au = ln_bounds(d["a"], bits)
    bl, bu = ln_bounds(d["b"], bits)
    cl, cu = ln_bounds(d["c"], bits)
    assert d["rank2"] > 0
    return (2 * cl - 2 * au - bu) / d["rank2"], (2 * cu - 2 * al - bl) / d["rank2"]


def vertex_spins():
    """The 16 signed Walsh transforms in the order 00,01,10,11."""
    for s in range(16):
        yield tuple(
            (-1 if c == 3 else 1)
            * sum(
                (-1) ** (((i & c).bit_count() + ((s >> i) & 1)) % 2) for i in range(4)
            )
            // 2
            for c in range(4)
        )


def finite_lift(n, edges, fields, alpha, beta):
    """Trace all spins on a 4-cover. Inputs are integral multiples of log(2)."""
    bonds = []
    for i, (u, v, k) in enumerate(edges):
        b = ((alpha >> i) & 1) + 2 * ((beta >> i) & 1)
        for a in range(4):
            bonds.append((4 * u + a, 4 * v + (a ^ b), k))
    exponent = 4 * (sum(k for _, _, k in edges) + sum(fields))
    result = 0
    for s in range(1 << (4 * n)):
        cost = sum(k * (((s >> u) ^ (s >> v)) & 1) for u, v, k in bonds) + sum(
            h * ((s >> (4 * i)) & 15).bit_count() for i, h in enumerate(fields)
        )
        result += 1 << (2 * (exponent - cost))
    return F(result, 1 << exponent)
