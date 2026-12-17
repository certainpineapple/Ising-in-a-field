"""Endpoint enclosures and consistency across real fields."""

import unittest
from fractions import Fraction as F
from itertools import product
from unittest.mock import patch
from inverse_generate import generate
from inverse_bounds import bounds
from inverse_phases import Phase, free_chi, chi_bounds


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def brute_free(q):
    edges = [
        (i, j)
        for i in range(9)
        for j in range(i + 1, 9)
        if (j - i == 1 and i // 3 == j // 3) or j == i + 3
    ]
    a = b = z = F(0)
    for s in product([-1, 1], repeat=9):
        r = q ** sum(s[i] != s[j] for i, j in edges)
        z += r
        a += s[4] * sum(s) * r
        b += (
            s[4]
            * sum(c * (int(i % 3 != 1) + int(i // 3 != 1)) for i, c in enumerate(s))
            * r
        )
    return a / z, (1 - q) / (1 + q) * b / z


class Phases(unittest.TestCase):
    def test_no_table(self):
        with patch(
            "pathlib.Path.read_text", side_effect=AssertionError("reference table")
        ):
            b = generate(5)
            p = Phase(F(1, 4), 5, table=b).optimize(20)
            self.assertTrue(0 <= p.e < 1)
            self.assertTrue(
                overlap(
                    p.solve(F(1, 3))["M"], bounds(F(1, 4), F(1, 3), 5, table=b)["M"]
                )
            )

    def test_boxes(self):
        q = F(9, 10)
        a, b = chi_bounds(q, 5)
        l, h = bounds(q, 1)["chi"]
        self.assertTrue(F(124991279, 10**8) <= a <= l <= h <= b <= F(124991300, 10**8))
        self.assertIsNone(chi_bounds(F(42, 100), 1)[1])
        with self.assertRaisesRegex(ValueError, "radius"):
            Phase(F(42, 100), L=1)

    def test_endpoint_cuts(self):
        full = Phase(F(9, 10)).optimize()
        self.assertEqual(full.r, 1)
        self.assertGreater(full.D(F(1)), 0)
        cold = Phase(F(1, 5)).optimize(1)
        self.assertEqual(cold.r, 0)
        self.assertTrue(0 < cold.e < 1)
        for p in [cold, full]:
            for y in [F(1, 2**130), 1 - F(1, 2**90)]:
                r = p.solve(y)
                self.assertTrue(0 < r["M"][0] <= r["M"][1] <= 1)
                self.assertTrue(0 <= r["dp"][0] <= r["dp"][1])

    def test_free_enumeration(self):
        for q in [F(1, 2), F(9, 10), F(41, 100)]:
            self.assertEqual(free_chi(q, 1), brute_free(q))

    def test_strong_and_weak(self):
        for q in [F(1, 5), F(2, 5), F(1, 2), F(9, 10)]:
            P = Phase(q, L=4 if q == F(1, 2) else 0).optimize()
            for y in [F(1, 8), F(3, 5), F(999999, 1000000)]:
                u = P.solve(y)
                t = bounds(q, y)
                for name in ["dp", "p", "M"]:
                    self.assertTrue(overlap(t[name], u[name]), (q, y, name))
            if q == F(1, 5):
                self.assertLess(2 * P.e / (1 - P.e), F(1672, 10**6))
            if q == F(9, 10):
                self.assertLess(2 * P.e / (1 - P.e), F(408, 10**24))


if __name__ == "__main__":
    unittest.main()
