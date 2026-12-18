"""Small active graphs, replica signs and rational checks of the two limits."""

import unittest
from math import prod
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from check_five_rates import small_counterexample, rotated_ratio
from four_sheet_check import lift_ratios, ratio_interval


def spin_expect(n, edges, fields, V, A=()):
    # exp(K_e)=2^k_e, exp(H_v)=2^h_v. Deleted spins are not summed over.
    total = F(0)
    for state in product((-1, 1), repeat=len(V)):
        s = dict(zip(V, state))
        expo = sum(fields[v] * s[v] for v in V)
        expo += sum(k * s[v] * s[u] for v, u, k in edges if v in s and u in s)
        total += F(2) ** expo * prod(s[i] for i in A)
    return total


def check_current(n, edges, h, x, y, z):
    V = tuple(range(n))

    @lru_cache(None)
    def obs(B, A=()):
        return spin_expect(n, edges, h, B, A)

    den = obs(V)
    mx, my, mz = (obs(V, (v,)) / den for v in (x, y, z))
    exy, exz, eyz = (obs(V, k) / den for k in ((x, y), (x, z), (y, z)))
    trip = obs(V, (x, y, z)) / den - mx * eyz - my * exz - mz * exy + 2 * mx * my * mz
    U = exy - mx * my
    T1 = U1 = 0
    for mask in product((0, 1, 2), repeat=len(edges)):
        # 0 absent, 1 odd, 2 strictly positive even.
        A = set()
        E = set()
        w = F(1)
        for (u, v, k), kind in zip(edges, mask):
            if not kind:
                continue
            E.add((u, v))
            b = F(2) ** (2 * k)
            if kind == 1:
                w *= (b - 1 / b) / 2
                A.symmetric_difference_update((u, v))
            else:
                w *= (b + 1 / b) / 2 - 1
        if A != {x, y}:
            continue
        B = {x}
        for _ in range(n):
            for u, v in E:
                if u in B or v in B:
                    B.update((u, v))
        if not all(u in B and v in B for u, v in E):
            continue
        left = tuple(sorted(set(V) - B))
        w *= 2 ** len(B) * (obs(left) / den) ** 2
        after = 0 if z in B else obs(left, (z,)) / obs(left)
        U1 += 2 * w
        T1 += 4 * w * (mz - after)
    return U, U1, -trip, T1


class TestBranches(unittest.TestCase):
    def test_centered_polynomial(self):
        for state in product((-1, 1), repeat=4):
            s = sum(state)
            for m in (F(1, 7), F(-3, 4), 1, 0):
                a = sum(
                    prod(state[i] - m for i in idx) for idx in permutations(range(4), 3)
                )
                b = s**3 - 6 * m * s * s + (18 * m * m - 10) * s + 24 * m * (1 - m * m)
                self.assertEqual(a, b)

    def test_two_and_three_point(self):
        e = ((0, 1, 1), (1, 2, 2), (0, 2, 1), (2, 3, 1), (1, 4, 1), (3, 4, 2))
        for h in ((1, 1, 1, 1, 1), (2, 0, 1, 0, 2), (0, 0, 0, 0, 0)):
            for pts in ((0, 3, 4), (2, 4, 1), (0, 1, 2)):
                a, b, c, d = check_current(5, e, h, *pts)
                self.assertEqual(a, b)
                self.assertEqual(c, d)
                self.assertGreater(a, 0)
                self.assertGreaterEqual(c, 0)
                if sum(h):
                    self.assertGreater(c, 0)

    def test_counterexample(self):
        a, b, c, d = small_counterexample()
        self.assertGreater(a, F(59, 10**9))
        self.assertGreater(b, F(28, 10**7))
        self.assertGreater(c, F(897, 10**10))
        self.assertGreater(d, F(431, 10**8))

    def test_rotated(self):
        p, (a, b) = rotated_ratio(3, F(1, 2), F(1, 3))
        self.assertTrue(0 < p < 1)
        self.assertLessEqual(a, b)
        self.assertGreater(a, F(11485289, 10**8))
        self.assertLess(b, F(11485290, 10**8))
        for i in (12, 20):
            X = F(1, 2**i)
            p, (a, b) = rotated_ratio(3, F(1, 2), X)
            # Small-X limit b_m/(2 a_m) with m=3 and Y=1/4.
            target = F(8, 9)
            self.assertLess(abs(a / X - target), 5 * X)
            self.assertLess(abs(b / X - target), 5 * X)

    def test_axial_ratio(self):
        for q, x, v in [
            (F(1, 2), F(5, 6), 29678798),
            (F(1, 2), F(1, 3), 97066962),
            (F(2, 3), F(9, 10), -92544520),
        ]:
            a, b = ratio_interval(lift_ratios(3, q, x))
            self.assertLess(F(v, 10**8), a)
            self.assertLess(b, F(v + 1, 10**8))


if __name__ == "__main__":
    unittest.main()
