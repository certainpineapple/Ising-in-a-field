"""Exact polynomial and finite-field operations for the layer formulas."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from corner_poles import evaluate


def newton(x, f, m, p):
    if len(set(x)) != len(x) or len(x) != len(f) or len(x) <= m:
        raise ValueError("angle nodes")
    a = [0] * (m + 1)
    g = [1]
    for i in range(m + 1):
        b = (f[i] - evaluate(a, x[i], p)) * pow(evaluate(g, x[i], p), -1, p) % p
        for j, c in enumerate(g):
            a[j] = (a[j] + b * c) % p
        g = [(d - x[i] * c) % p for c, d in zip(g + [0], [0] + g)]
    if any((evaluate(a, v, p) - w) % p for v, w in zip(x, f)):
        raise ArithmeticError("angular degree exceeded")
    return a


def prod(a, b, N, p):
    c = [0] * (N + 1)
    for h, k in enumerate(a):
        if k:
            for i, v in enumerate(b[: N + 1 - h]):
                if v:
                    c[h + i] += k * v
    return [v % p for v in c]


@lru_cache(None)
def _binomials(x):
    return [F(1)]


def choose(x, j):
    if j < 0:
        return 0
    v = _binomials(x)
    while len(v) <= j:
        h = len(v)
        v.append(v[-1] * F(x - h + 1, h))
    return v[j]


@lru_cache(None)
def power_s(v, d):
    """[z^d](1+s z+z^2)^v as a polynomial in s."""
    return {d - 2 * h: choose(v, d - h) * comb(d - h, h) for h in range(d // 2 + 1)}


@lru_cache(None)
def sym(q):
    """eta^q+eta^(-q), or 1 at q=0, as a polynomial in s=eta+1/eta."""
    if q == 0:
        return {0: 1}
    return {
        q - 2 * h: (-1) ** h * F(q, q - h) * comb(q - h, h) for h in range(q // 2 + 1)
    }
