"""Rational enclosure of pressure and magnetization using the junction expansion.

Positive real field, exact rational q,z in (0,1). The only nonalgebraic
operation is log, bounded by the Taylor remainder of atanh.
"""

from fractions import Fraction as F
from math import lcm
from brick_series import density
from junction_series import local_table, radii, junction_rectangle
from strip_bounds import decimal_end
from rational_functions import log_interval


def enclosure(q, z, n, grouped=True, limit=None):
    q, z = F(q), F(z)
    if not (0 < q < 1 and 0 < z < 1 and n >= 1):
        raise ValueError("positive order and q,z in (0,1) required")
    R = radii(q, z)[int(grouped)]
    if R >= 1:
        raise ValueError("the grouped remainder bound fails, use grouped=False")
    W, M0, norm = local_table(q, z)
    # Clear the common denominator of every dual pair. Each block is visited
    # exactly once per contribution, including the inactive ones.
    scale = lcm(*(v.denominator for i in range(256) for v in norm(i)))
    table = [(int(a * scale), int(b * scale)) for a, b in map(norm, range(256))]

    def calc(w, h, k, unused):
        den = scale ** (w * h)
        data = junction_rectangle(w, h, k, table.__getitem__, grouped, limit=limit)
        assert data[0] == (den, 0)
        return [(F(a, den), F(b, den)) for a, b in data]

    coeff = density(n, norm, calc)
    a, b = log_interval(W / (q**8 * z**4))
    p = sum(x for x, _ in coeff)
    m = M0 + sum(y for _, y in coeff)
    remainder = R ** (n + 1) / (1 - R)
    dp = remainder / ((4 if grouped else 2) * (n + 1))
    dm = 2 * M0 * remainder
    return (a / 8 + p - dp, b / 8 + p + dp), (m - dm, m + dm)


if __name__ == "__main__":
    for q, z, n in ((F(1, 16), F(1, 4), 4), (F(1, 16), F(1, 16), 3)):
        print("q,z,n", q, z, n)
        for name, (a, b) in zip(("p", "M"), enclosure(q, z, n, limit=n + 1)):
            print(name, decimal_end(a, False, 18), decimal_end(b, True, 18))
