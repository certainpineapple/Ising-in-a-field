"""Exact rotation interpolation of two Ising spins fed by exterior legs.

Rational q=e^-2K and z=e^-2H, 0<q,z<1. Two extra flags on the block
holding the leaves distinguish powers of the rotation variable.
"""

from fractions import Fraction as F
from math import lcm

from brick_series import density
from junction_series import local_table, junctions
from rational_functions import log_interval
from sparse_brick import rectangle
from strip_bounds import decimal_end


def parameters(q, z):
    a = z * (q + z) / (1 + q * z)
    r = a * (q + a) / (1 + q * a)
    tau = (r - q * a) / (r * (1 + q * a))
    return a, r, tau


def states(w, h, periodic=False):
    for (left, right, base), choices in junctions(w, h, True, periodic):
        x, y, both = [p[0] for p in choices]
        offset = 12 * base
        # Receiving pair occupies ports 4,5 (bottom) or 6,7 (top).
        pos = 0 if ((both >> (offset + 4)) & 3) == 3 else 1
        flag = 1 << (offset + 8 + pos)
        yield (
            (left, right, base),
            ((flag, 1), (x, 1), (y, 1), (both, 1), (both | flag, 2)),
        )


def local(q, z):
    W, M0, norm = local_table(q, z)
    a, r, t = parameters(q, z)
    table = []
    for mask in range(1024):
        weight = 1 + 0 * q
        for side in range(2):
            lab = (mask >> (4 + 2 * side)) & 3
            special = (mask >> (8 + side)) & 1
            if lab == 0:
                weight *= t if special else 1
            elif lab == 3:
                weight *= (1 if special else t) / (a * a)
            elif not special:
                weight *= (1 - t) / (q * a)
            else:
                weight *= 0
        p, m = norm(mask & 255)
        table.append((weight * p, weight * m))
    return W, M0, table


def coefficients(q, z, n, limit=None):
    q, z = F(q), F(z)
    if not (0 < q < 1 and 0 < z < 1 and n >= 1):
        raise ValueError("positive order and q,z strictly between 0 and 1 required")
    W, M0, table = local(q, z)
    scale = lcm(*(v.denominator for pair in table for v in pair))
    ints = [(int(a * scale), int(b * scale)) for a, b in table]

    def calc(w, h, k, unused):
        den = scale ** (w * h)
        data = rectangle(w, h, k, ints.__getitem__, limit=limit, events=states(w, h))
        assert data[0] == (den, 0)
        return [(F(a, den), F(b, den)) for a, b in data]

    return W, M0, density(n, table.__getitem__, calc)


def enclosure(q, z, n, limit=None):
    q, z = F(q), F(z)
    W, M0, coeff = coefficients(q, z, n, limit)
    a, r, t = parameters(q, z)
    loglo, loghi = log_interval(W / (q**8 * z**4 * (1 + t * r) ** 2))
    p = sum(x * r**k for k, (x, _) in enumerate(coeff))
    m = M0 + sum(y * r**k for k, (_, y) in enumerate(coeff))
    tail = r ** (n + 1) / (1 - r)
    dp, dm = tail / (2 * (n + 1)), 2 * M0 * tail
    return (loglo / 8 + p - dp, loghi / 8 + p + dp), (m - dm, m + dm)


if __name__ == "__main__":
    for q, z, n in (
        (F(1, 2), F(1, 2), 3),
        (F(1, 16), F(1, 4), 3),
        (F(1, 16), F(1, 16), 3),
    ):
        print("q z n and a r tau", q, z, n, parameters(q, z))
        for name, (lo, hi) in zip(("p", "M"), enclosure(q, z, n, limit=n + 1)):
            print(name, decimal_end(lo, False, 18), decimal_end(hi, True, 18))
