"""Finite exact checks of the pinned-centre identity.
Integer pairs encode Gaussian integers. Common spin-independent factors cancel.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def acc(table, k, z):
    a, b = table[k]
    table[k] = a + z[0], b + z[1]


def total(seq):
    a, b = 0, 0
    for x, y in seq:
        a += x
        b += y
    return a, b


def norm2(z):
    return z[0] ** 2 + z[1] ** 2


def example(salt=0):
    # l=2. Central block [0,2)^2, local square [-2,4)^2. Both mixed signs.
    M = 100000
    pts = [
        (0, 0),
        (1, 0),
        (0, 1),
        (1, 1),
        (2, 0),
        (2, 1),
        (3, 0),
        (4, 0),
        (4, 1),
        (6, 0),
        (5, 0),
        (-1, 0),
        (-2, 0),
        (-3, 0),
    ]
    n = len(pts)
    T = [i for i, (x, y) in enumerate(pts) if 0 <= x < 2 and 0 <= y < 2]
    U = [i for i, (x, y) in enumerate(pts) if -2 <= x < 4 and -2 <= y < 4]
    S = [
        i for i, (x, y) in enumerate(pts) if i not in U and -4 <= x < 6 and -4 <= y < 6
    ]
    edges = [
        (i, j)
        for i, (x, y) in enumerate(pts)
        for j, (a, b) in enumerate(pts)
        if i < j and abs(a - x) + abs(b - y) == 1
    ]
    # tanh J_e <= 1/100. High-temperature path bound for q_beta(2).
    t = F(1, 100)
    q = 8 * t * (3 * t) ** 2 / (1 - 3 * t)
    assert q < F(1, 1024)
    assert F(2, M) * 2 * 6**2 < F(1, 256)
    assert (F(17, 16) ** 16) * F(2, 255) < F(1, 33)
    # The square roots in the phase normalization are avoided using
    # exp(i eta) = ((M+i)^2)/(M^2+1).
    zs = (0, 0)
    W = defaultdict(lambda: zs)
    d = defaultdict(lambda: zs)
    shell = defaultdict(lambda: zs)
    weights = defaultdict(int)
    prob = defaultdict(int)
    a0 = (1,) * len(T)
    plus = (1,) * len(S)
    for spins in product((-1, 1), repeat=n):
        a = tuple(spins[i] for i in T)
        tau = tuple(spins[i] for i in S)
        v = 1
        for i, j in edges:
            v *= 100 + (i + j + salt) % 4 + spins[i] * spins[j]
        inn = ext = (1, 0)
        for i, s in enumerate(spins):
            r = (i + salt) % 4 + 2
            v *= r + (-1) ** (i + salt) * s
            z = (M * M - 1, 2 * M * s * (-1) ** ((i + salt) // 2))
            if i in U:
                inn = mul(inn, z)
            else:
                ext = mul(ext, z)
        prob[tau] += v
        weights[tau, a] += v
        acc(W, a, mul((v, 0), mul(inn, ext)))
        acc(d, (tau, a), mul((v, 0), inn))
        if a == a0:
            acc(shell, tau, mul((v, 0), ext))
    C = total(shell.values())
    assert norm2(C) > 0
    for tau in prob:
        r = F(weights[plus, a0] * prob[tau], weights[tau, a0] * prob[plus])
        assert 1 <= r <= 1 / (1 - 4 * q)
        for a in W:
            assert r * F(weights[tau, a], prob[tau]) >= F(weights[plus, a], prob[plus])
    # Unnormalized reconstruction for every central configuration, even
    # extremely small weights: cancel p_*(a0), C and the phase denominators.
    for a in W:
        got = total(
            mul(shell[tau], mul((F(1, weights[tau, a0]), 0), d[tau, a])) for tau in prob
        )
        assert got == W[a]
    assert norm2(total(W.values())) > 0

    def check_norm(values, target):
        # l1 <= sqrt(sum |v|^2/p) for arbitrary positive probabilities p.
        raw = total(values.values())
        bound = sum(F(norm2(v), target[k]) for k, v in values.items()) * sum(
            target.values()
        )
        return bound <= F(17, 16) ** 2 * norm2(raw)

    assert check_norm(W, {a: sum(weights[tau, a] for tau in prob) for a in W})
    assert check_norm(shell, {tau: weights[tau, a0] for tau in prob})
    return n, len(W), len(prob)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for k in (0, 1, 2):
        print("sites, centre states, shell states", example(k))
