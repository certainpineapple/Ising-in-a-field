"""Homogeneous edge of the two-direction Ising cylinder determinant.
Exact rational constants. Evaluation works for formal packing with integer Y.
"""

from fractions import Fraction as F
from math import comb
from functools import lru_cache


@lru_cache(None)
def quarter(k):
    """4^k (1/4)_k / k!"""
    return F(1) if k == 0 else quarter(k - 1) * F(4 * k - 3, k)


@lru_cache(None)
def weights(k, with_g):
    if not with_g:
        return quarter(k)
    return sum(quarter(k - r) * (comb(2 * r, r) // (r + 1)) for r in range(k + 1))


@lru_cache(None)
def rising(k, j):
    """(k+1/2)_j/j!"""
    if j == 0:
        return F(1)
    return rising(k, j - 1) * F(2 * k + 2 * j - 1, 2 * j)


@lru_cache(None)
def coeff(i, j, with_g=False):
    if i < 0 or j < 0:
        return F(0)
    return sum(
        weights(k, with_g)
        * rising(2 * k + int(with_g), i + j - 2 * k)
        * comb(i + j - 2 * k, i - k)
        for k in range(min(i, j) + 1)
    )


@lru_cache(None)
def constants(i, j):
    i, j = abs(i), abs(j)
    if not i + j:
        raise ValueError("zero frequency has a separate constant term")
    A = coeff(i - 1, j) + coeff(i, j - 1)
    B = coeff(i - 2, j, True) + coeff(i - 1, j - 1, True) + coeff(i, j - 2, True)
    return A, B


def front(i, j, Y):
    n = abs(i) + abs(j)
    A, B = constants(i, j)
    return Y ** (2 * n - 2) * (1 - Y) ** (2 * n - 1) * (B - (A + B) * Y)
