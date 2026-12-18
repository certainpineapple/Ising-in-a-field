"""Exact Bernstein coordinates for the majority probabilities.

Rows are integers lambda[n,r]; divide by C(2n,n) C(4n,r).
Two conversions from the pressure and inverse tables.
"""

from fractions import Fraction as F
from math import comb
from pressure_inverse import add, times, series_table, load_table


def from_pressure(A):
    """Use the field coefficients in Y=q^2."""
    out = [[1]]
    for n in range(1, len(A)):
        poly = [comb(2 * n, n)] + [0] * (2 * n)
        for j in range(1, n + 1):
            poly = add(poly, A[j], -2 * comb(2 * n, n + j))
        if any(poly[2 * n + 1 :]):
            raise ArithmeticError("degree")
        out.append(
            [
                sum(c * comb(4 * n - 2 * i, r) for i, c in enumerate(poly[: 2 * n + 1]))
                for r in range(4 * n + 1)
            ]
        )
    return out


def from_inverse(B):
    """Use m_n(v) = [z^n] B(z,v)^(2n), then v=u(2+u)."""
    powers = [[1]] + [[0] for _ in B[1:]]
    out = [[1]]
    for n in range(1, len(B)):
        for _ in range(2):
            for j in range(len(B) - 1, 0, -1):
                for i in range(1, j + 1):
                    powers[j] = add(powers[j], times(powers[j - i], B[i]))
        row = [0] * (4 * n + 1)
        for j, c in enumerate(powers[n]):
            if c:
                for r in range(n + j + 1):
                    row[n + j + r] += c * comb(n + j, r) * 2 ** (n + j - r)
        out.append(row)
    return out
