"""Independent small-graph and limiting checks. Run with python -B scripts/test_strip_bounds.py."""

import math
import unittest
from fractions import Fraction as F
from itertools import product

import mpmath as mp

from strip_bounds import bounds, column, magnetization


def real(f):
    return mp.mpf(f.numerator) / f.denominator


def direct_pressure(n, q, z, front):
    """Build the symmetric spin transfer matrix from the physical energy."""
    K, H = -mp.log(real(q)) / 2, -mp.log(real(z)) / 2
    states = list(product((-1, 1), repeat=n))

    def diagonal(s):
        return H * sum(s) + K * (
            sum(i * j for i, j in zip(s, s[1:])) + front * s[0] + s[-1]
        )

    T = mp.matrix(
        [
            [
                mp.exp(
                    (diagonal(s) + diagonal(t)) / 2
                    + K * sum(i * j for i, j in zip(s, t))
                )
                for s in states
            ]
            for t in states
        ]
    )
    return mp.log(max(mp.eigsy(T, eigvals_only=True)))


class TestBounds(unittest.TestCase):
    def test_exact_matrix(self):
        q, z = F(3, 5), F(5, 8)
        for n, front in product(range(1, 5), (0, 1)):
            mat, scale, _ = column(n, q, z, front)
            for j in range(1 << n):
                col = mat([int(k == j) for k in range(1 << n)])
                for i, entry in enumerate(col):
                    s = [(i >> r) & 1 for r in range(n)]
                    walls = sum(a != b for a, b in zip(s, s[1:]))
                    walls += front * s[0] + s[-1] + (i ^ j).bit_count()
                    self.assertEqual(F(entry, scale), q**walls * z ** sum(s))

    def test_both_strip_energies(self):
        with mp.workdps(55):
            for q, z in [(F(1, 2), F(1, 2)), (F(2, 5), F(49, 50)), (F(1, 3), F(1))]:
                for n in (2, 3):
                    for (lo, hi), front in zip(bounds(n, q, z), (1, 0)):
                        a = direct_pressure(n, q, z, front) - direct_pressure(
                            n - 1, q, z, front
                        )
                        self.assertLessEqual(real(lo), mp.exp(2 * a))
                        self.assertLessEqual(mp.exp(2 * a), real(hi))

    def test_nested_and_high_field(self):
        with mp.workdps(66):
            for q, z in [
                (F(1, 2), F(1, 2)),
                (F(2, 5), F(49, 50)),
                (F(1, 3), F(1)),
                (F(3, 5), F(1, 10**5)),
            ]:
                Q, Z = real(q), real(z)
                last_l, last_u = 0, math.inf
                cache = {}
                for n in range(2, 7):
                    (a, b), (c, d) = bounds(n, q, z, 160, cache=cache)
                    self.assertTrue(last_l < a <= b < c <= d < last_u)
                    last_l, last_u = b, c
                    gap = mp.log(real(d / a)) / 2
                    self.assertLess(gap, mp.log((1 + Z) / (1 + Q * Z)) / (n - 1))
                    g = Q**3 * (Q**2 * (1 - Q**2)) ** (n - 1)
                    self.assertLess(gap, (1 - Q) * Z**n * (2 * Z + g) / (1 + g * Z / 2))
                    if Z < mp.mpf("0.001"):
                        self.assertLess(
                            abs(gap / ((1 - Q) * Z**n * g) - 1), mp.mpf("0.001")
                        )

    def test_zero_field_onsager(self):
        with mp.workdps(48):
            for q in (F(1, 3), F(1, 2), F(2, 5)):
                K = -mp.log(real(q)) / 2
                t = 2 * mp.tanh(2 * K) / mp.cosh(2 * K)
                p = (
                    mp.log(2 * mp.cosh(2 * K))
                    + mp.quad(
                        lambda x: mp.log((1 + mp.sqrt(1 - t * t * mp.sin(x) ** 2)) / 2),
                        [0, mp.pi / 2],
                    )
                    / mp.pi
                )
                (a, _), (_, b) = bounds(7, q, F(1))
                self.assertTrue(real(a) < mp.exp(2 * p) < real(b))

    def test_magnetization_independent_secant(self):
        # Coarser bounds from pressure convexity only, without an interpolation formula.
        q, z, r = F(1, 2), F(1, 2), F(10001, 10000)
        cache = {}

        def pressure(v):
            (a, _), (_, b) = bounds(8, q, v, cache=cache)
            return math.log(a) / 2, math.log(b) / 2

        l, _ = pressure(z)
        delta = math.log(r) / 2
        mlo = (l - pressure(z * r)[1]) / delta
        mhi = (pressure(z / r)[1] - l) / delta
        for pairs in (2, 3, 4):
            a, b = magnetization(8, q, z, pairs, F(51, 50), cache=cache)
            self.assertTrue(mlo <= a <= b <= mhi)

    def test_cut_gap_by_enumeration(self):
        # A 2 by 3 cylinder. Enumerate codewords separately from spin summation.
        q, z = F(1, 2), F(2, 3)
        t, u = (1 - q) / (1 + q), (1 - z) / (1 + z)
        edges = [(i, 3 * (i // 3) + (i + 1) % 3) for i in range(6)] + [
            (k, k + 3) for k in range(3)
        ]
        # The far side already has a positive wall field K. A adds a near wall,
        # B pins the far row with an infinite additional field.
        graph = edges + [(i, 6) for i in range(3, 6)]
        code = [[F(0), F(0)], [F(0), F(0)]]
        # The six uniform field bits are determined by the other edge bits.
        extra = [(k, 6) for k in range(6)]
        for i in range(1 << (len(graph) + 6)):
            mask = 0
            for j, (a, b) in enumerate(graph + extra):
                if i >> j & 1:
                    mask ^= (1 << a) | (1 << b)
            j = i >> len(graph)
            num = (i % (1 << len(graph))).bit_count() + (j & 7).bit_count()
            value = t**num * u ** ((mask & 63).bit_count())
            code[int(bool(j & 7))][int(bool(j >> 3))] += value
        W00, W10 = code[0][0], code[0][0] + code[1][0]
        W01, W11 = code[0][0] + code[0][1], sum(map(sum, code))

        def partition(a, b):
            val = F(0)
            for s in product((0, 1), repeat=6):
                if b and any(s[3:]):
                    continue
                ne = sum(s[i] != s[j] for i, j in edges) + sum(s[3:]) + a * sum(s[:3])
                val += q**ne * z ** sum(s)
            return val

        self.assertEqual(
            W00 * W11 / (W01 * W10),
            partition(0, 0) * partition(1, 1) / (partition(0, 1) * partition(1, 0)),
        )


if __name__ == "__main__":
    unittest.main()
