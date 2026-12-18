"""Cylinder transfer and enclosures using a common positive lower bound."""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from strip_arithmetic import validate
from intervals import I, ln_bounds


def geometry(l, s):
    if type(l) is not int or type(s) is not int or l < 1 or not 0 <= s <= l:
        raise ValueError("require l>=1 and 0<=s<=l")
    g = gcd(l, s)
    L, S = l // g, s // g
    c = 0 if L == 1 else (-pow(S, -1, L)) % L
    d = (1 + S * c) // L
    assert L * d - S * c == 1
    return g, L, S, c, d


def rotate(x, k, g):
    k %= g
    return (x >> k) | ((x & ((1 << k) - 1)) << (g - k))


def rows(l, s):
    """Yield old word, shifted word, new minus count and directed run starts."""
    g, L, S, c, d = geometry(l, s)
    mask = (1 << g) - 1
    width = 1 << l
    for i in range(width):
        old1 = rotate((i >> ((L - 1) * g)) & mask, c, g)
        if S:
            old2 = rotate((i >> ((S - 1) * g)) & mask, d, g)
        for y in range(1 << g):
            if not S:
                old2 = rotate(y, d, g)
            j = ((i << g) & (width - 1)) | y
            power = (y & ~old1).bit_count() + (y & ~old2).bit_count()
            yield i, j, y.bit_count(), power


def convergence(gates, size, L, epsilon, den, bits, max_rounds):
    """For a strictly positive power A return approximate right vector x and
    bounds on Perron(A) and on min_i(v_i/x_i) with max_i(v_i/x_i)=1.
    A is the L-th power of a rational step; gates carry its cleared numerators.
    """
    v = [1] * size
    for count in range(1, max_rounds + 1):
        z = v
        for _ in range(L):
            y = [0] * size
            for i, j, c in gates:
                y[i] += c * z[j]
            z = y
        a = b = 0
        for j in range(1, size):
            if z[j] * v[a] < z[a] * v[j]:
                a = j
            if z[j] * v[b] > z[b] * v[j]:
                b = j
        diff = z[b] * v[a] - z[a] * v[b]
        base = z[a] * v[b]
        if diff * epsilon.denominator * (1 << (bits + 6)) <= base * epsilon.numerator:
            low = F(z[a], v[a] * den)
            high = F(z[b], v[b] * den)
            return v, low, high, count
        v = z
    raise ArithmeticError("positive-power iteration cap reached; no certificate")


@lru_cache(maxsize=256)
def cylinder(l, s, Y, X, bits=120, max_rounds=4000):
    """Enclose the reduced pressure and magnetization on one cylinder.
    The reduced pressure omits 2K+H. l>=s>=0.
    """
    validate(Y, X, bits)
    g, L, S, c, d = geometry(l, s)
    size = 1 << l
    den = Y.denominator ** (2 * g) * X.denominator**g
    ew = [Y.numerator**k * Y.denominator ** (2 * g - k) for k in range(2 * g + 1)]
    fw = [X.numerator**k * X.denominator ** (g - k) for k in range(g + 1)]
    gates = [(i, j, ew[r] * fw[a]) for i, j, a, r in rows(l, s)]
    eps = Y ** (2 * l)
    v, a, b, steps = convergence(gates, size, L, eps, den**L, bits, max_rounds)
    u, c, d, steps2 = convergence(
        [(j, i, w) for i, j, w in gates], size, L, eps, den**L, bits, max_rounds
    )
    a, b = max(a, c), min(b, d)
    assert 0 < a <= b
    p = I(ln_bounds(a, bits + 8)[0] / l, ln_bounds(b, bits + 8)[1] / l).round(bits)
    z = neg = 0
    for i, (x, y) in enumerate(zip(v, u)):
        z += x * y
        neg += (i & ((1 << g) - 1)).bit_count() * x * y
    occ = F(neg, g * z)
    factor = (1 - F(1, 1 << (bits + 6))) ** 2
    M = I(1 - 2 * occ / factor, 1 - 2 * occ * factor).round(bits)
    return p, M, max(steps, steps2)
