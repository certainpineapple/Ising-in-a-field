"""Finite checks for the temperature estimates and first-component bound."""

from fractions import Fraction as F
from math import comb
from itertools import combinations
from pathlib import Path
import json
import unittest

from local_table import critical_index, gamma
from pressure_inverse import evalpoly
from replica_coefficients import CheckGraph, connected
from test_response_laws import normalize


class Thermal(unittest.TestCase):
    def test_decimal_constants(self):
        # Compare fractional powers entirely by raising to integer powers.
        A = F(1759, 1000)
        self.assertGreater((A * 14 / 15) ** 15, 1694)
        self.assertGreater(F(137, 100) ** 8, 12)
        self.assertLess(F(50 * 31, 30) + F(137, 100) + 15 * A / 16, 56)
        self.assertGreater(F(17, 10) ** 8, 64)
        self.assertLess(F(137, 100) + F(17, 10) * A, 5)
        self.assertLess(112**8 * 15**4, 5**8 * 64**7 * 8**4)
        self.assertGreater(F(7, 5) ** 8, 14)
        self.assertLess(2 * A + F(7, 5) + F(1, 256), 5)
        # 4*sqrt(2)/(sqrt(2)-1) = 8+4*sqrt(2) < 14.
        self.assertLess(2 * 4**2, (14 - 8) ** 2)

    def test_critical_column(self):
        # Check the index without requiring a numerical critical temperature.
        path = Path(__file__).resolve().parents[1] / "data" / "bernstein46.json"
        rows = json.loads(path.read_text(encoding="utf8"))
        for n, row in enumerate(rows[1:], 1):
            g = gamma(row)
            r = critical_index(n)
            self.assertLess((8 * n - r - 1) ** 2, 32 * n * n)
            self.assertGreater((8 * n - r) ** 2, 32 * n * n)
            self.assertTrue(0 <= g[r] <= 1)
            if n == 46:
                self.assertEqual(r, 107)
                self.assertTrue(
                    F("0.99634862") ** 30 < n * g[r] ** 30 < F("0.99634864") ** 30
                )

    def test_component_pressure_factor(self):
        # A 3 x 3 torus. For connected sets up to size three the field-independent
        # factor k is positive and cancels. Take a ninth power to avoid roots.
        edges = []
        for i in range(3):
            for j in range(3):
                v = 3 * i + j
                for w in (3 * ((i + 1) % 3) + j, 3 * i + (j + 1) % 3):
                    edges.append((min(v, w), max(v, w)))
        for q in [F(1, 3), F(3, 4)]:
            G = CheckGraph(9, [(a, b, q) for a, b in edges])
            x0, x1 = F(15, 16), F(7, 16)

            def values(V):
                p = normalize(G.zz(V), 0)
                return evalpoly(p, x0), evalpoly(p, x1)

            p0, p1 = values(G.V)
            ratio = (x1 / x0) ** 9 * (p0 / p1) ** 2
            counts = []
            for d in (1, 2, 3):
                count = 0
                for rest in combinations(range(1, 9), d - 1):
                    D = frozenset((0, *rest))
                    if not connected(D, [e for e in edges if set(e) <= D]):
                        continue
                    count += 1
                    z0, z1 = values(G.V - D)
                    w0 = x0**d * (z0 / p0) ** 2
                    w1 = x1**d * (z1 / p1) ** 2
                    self.assertLessEqual((w1 / w0) ** 9, ratio**d)
                counts.append(count)
            self.assertEqual(counts, [1, 4, 14])

    def test_positive_series_estimate(self):
        # n*x^(n-1)*(1-x) <= 1-x^n for each term of the positive series.
        for n in range(1, 47):
            self.assertLessEqual(comb(2 * n, n) ** 2 * (n + 1), 16**n)
            for x in (F(0), F(1, 10), F(1, 2), F(9999, 10000), F(1)):
                self.assertLessEqual(n * x ** (n - 1) * (1 - x), 1 - x**n)


if __name__ == "__main__":
    unittest.main()
