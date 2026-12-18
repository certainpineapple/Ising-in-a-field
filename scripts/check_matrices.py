"""Exact corner checks and an independent contraction of periodic trial vectors."""
from fractions import Fraction as F
from itertools import product

import numpy as np

import corner_cones as cones
import corner_exterior as exterior


def trial(length):
    q, r, x = F(3, 5), F(4, 5), F(2, 7)
    v = np.array([[1, 0], [q, r]], dtype=object)
    pair = [np.array(m, dtype=object) for m in ([[2, -1], [3, 4]], [[-1, 1], [0, 2]])]
    E = sum(np.kron(a, a) for a in pair)
    B = np.zeros((8, 8), dtype=object)
    for spin, z in enumerate(v):
        a = z[0]*pair[0] + z[1]*pair[1]
        B += x**spin * np.kron(np.outer(z, z), np.kron(a, a))
    bits = list(product(range(2), repeat=length))

    def amplitude(word):
        mat = np.eye(2, dtype=object)
        for i, bit in enumerate(word):
            a = pair[bit]
            mat = mat @ (a.T if i % 2 else a)
        return np.trace(mat)

    psi = [amplitude(w) for w in bits]
    norm = sum(c*c for c in psi)
    value = 0
    for s in bits:
        boundary = sum(a != b for a, b in zip(s, s[1:] + s[:1]))
        dot = 0
        for a, c in zip(bits, psi):
            for u, bit in zip(s, a):
                c *= v[u, bit]
            dot += c
        value += x**sum(s) * q**boundary * dot**2
    assert norm == np.trace(np.linalg.matrix_power(E @ E.T, length//2))
    assert value == np.trace(np.linalg.matrix_power(B @ B.T, length//2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(1, 9):
        exterior.cuts_check(n)
        exterior.pivot_check(n)
    for n in range(1, 5):
        assert exterior.make(n, F(3, 5), F(2, 7)) == exterior.raw(n, F(3, 5), F(2, 7))
    cases = sum(cones.check(n, a, b, c, s)
                for a, b, c, s in [(3, 4, 5, F(2, 3)), (5, 12, 13, F(7, 8))]
                for n in range(1, 6))
    for length in (2, 4, 6):
        trial(length)
    print("Cuts and modular pivots to side 8, spin sums to side 4,",
          cases, "cone sums, alternating contractions at lengths 2, 4 and 6 agree.")
