"""Exact loop-series check and numerical controls for the candidate bounds."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import unittest

import mpmath as mp

from pressure_comparison import predictions, examples, even_pressure, real
from pressure_probe import torus
from strip_bounds import bounds, half_log


def loop_counts():
    edges = torus(3)
    counts = Counter()
    deg = [0] * 9

    def visit(k, n):
        if k == len(edges):
            if 1 not in deg:
                counts[n, deg.count(3) // 2, deg.count(4)] += 1
            return
        i, j = edges[k]
        visit(k + 1, n)
        deg[i] += 1
        deg[j] += 1
        visit(k + 1, n + 1)
        deg[i] -= 1
        deg[j] -= 1

    visit(0, 0)
    return counts


class PressureComparisonTests(unittest.TestCase):
    def test_rational_loop_weights(self):
        # Exact cavity message x, with q,z determined by the fixed point.
        t, x = Q(1, 3), Q(3, 4)
        q = (1 - t) / (1 + t)
        z = (1 - x) / (1 + x) * ((1 + t * x) / (1 - t * x)) ** 3
        m = x * (1 + t) / (1 + t * x * x)
        r = t * (1 - x * x) / (1 - t * t * x * x)
        a = 4 * m * m / (1 - m * m)
        b = (
            ((1 + q) / 2) ** 2
            * ((1 + t * x) ** 4 + z * (1 - t * x) ** 4)
            / (1 + t * x * x) ** 2
        )
        counts = loop_counts()
        weight = sum(
            n * r**e * a**pairs * (1 + a) ** cross
            for (e, pairs, cross), n in counts.items()
        )
        zspin = sum(
            q ** sum(s[i] != s[j] for i, j in torus(3)) * z ** sum(s)
            for s in product((0, 1), repeat=9)
        )
        self.assertEqual(b**9 * weight, zspin)
        ev = sum(n * r**e for (e, pairs, cross), n in counts.items() if not pairs)
        theta = sum(
            e * n * r**e for (e, pairs, cross), n in counts.items() if not pairs
        ) / (18 * ev)
        # All patches on 9 sites overlap, so the single terms suffice.
        u, v = a * r**7 * (1 - theta) ** 17, a * r**8 * (1 - theta) ** 20
        self.assertGreaterEqual(weight, ev * (1 + 18 * (u + v)))

    def test_integral_and_density(self):
        with mp.workdps(42):

            def on(r):
                k = mp.atanh(r)
                g = 2 * mp.sinh(2 * k) / mp.cosh(2 * k) ** 2
                y = mp.quad(
                    lambda s: mp.log((1 + mp.sqrt(1 - (g * mp.sin(s)) ** 2)) / 2),
                    [0, mp.pi / 2],
                )
                return mp.log(1 + r * r) + y / mp.pi

            for r in (mp.mpf(1) / 4, mp.mpf(1) / 3):
                value, theta = even_pressure(r)
                self.assertLess(abs(value - on(r)), mp.mpf("1e-37"))
                self.assertLess(abs(theta - r * mp.diff(on, r) / 2), mp.mpf("1e-36"))

    def test_bounds_against_strips(self):
        with mp.workdps(42):
            for q, z in examples:
                p = predictions(q, z)
                self.assertTrue(p["mf"] < p["lifted"])
                self.assertTrue(p["lifted"] < p["bethe"] < p["patch"] < p["even"])
                self.assertTrue(p["bethe"] < p["even"] < p["branched"])
                _, (_, hi) = bounds(7, q, z)
                self.assertLess(max(p.values()), mp.log(real(hi)) / 2)


if __name__ == "__main__":
    unittest.main()
