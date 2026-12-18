from fractions import Fraction as F
from itertools import combinations
import unittest
import math
import numpy as np
from rotation_filter import Grid, evaluate
from local_rotations import get_jets, projected_derivative, schur, schur_bounds


def activity_coefficients(width, q, order):
    """Independent finite-torus high-field logarithmic derivative."""
    n = width**2
    nbr = [
        (1 << (i // width * width + (i + 1) % width)) | (1 << ((i + width) % n))
        for i in range(n)
    ]
    d, log = [F(1)], [F(0)]
    for k in range(1, order + 1):
        hist = [0] * (2 * k + 1)
        for s in combinations(range(n), k):
            mask = sum(1 << x for x in s)
            hist[sum((mask & nbr[x]).bit_count() for x in s)] += 1
        d.append(sum(a * q ** (4 * k - 2 * j) for j, a in enumerate(hist)))
        log.append(k * d[k] - sum(log[i] * d[k - i] for i in range(1, k)))
    return [a / n for a in log]


class RotationTest(unittest.TestCase):
    def test_face_expansion(self):
        for w, h in ((1, 3), (3, 1), (2, 2), (3, 2), (3, 3), (4, 3)):
            g = Grid(w, h)
            values, d, e = evaluate(g, 0.38, np.linspace(0.04, 0.62, g.n))
            self.assertTrue(np.all(values > 0))
            self.assertAlmostEqual(values[0], max(values), 11)
            self.assertAlmostEqual(d, values.mean(), 11)
            self.assertLess(e, 1e-10)

    def test_biased_zeros(self):
        g = Grid(3, 2)
        count = len(g.edges)
        bits = (np.arange(1 << count)[:, None] >> np.arange(count)) & 1
        poly = np.array([np.poly(-g.rotation(0.36, 1 - 2 * t)) for t in bits])
        for bias in (
            np.linspace(0.05, 0.98, count),
            np.full(count, 0.5),
            np.array([0.0, 1.0, 0.5, 0.8, 0.2, 1.0, 0.5]),
        ):
            prob = np.where(bits, bias, 1 - bias).prod(axis=1)
            roots = np.roots(prob @ poly)
            np.testing.assert_allclose(abs(roots), 1.0, rtol=1e-10)

    def test_jets(self):
        q = F(1, 2)
        data = get_jets(q, 4)
        self.assertEqual(
            projected_derivative(q, 4, data), activity_coefficients(6, q, 4)
        )
        for layer, jet in data:
            b, c = layer.b, layer.c
            lead = (1 - q * q) ** (b + c)
            if min(b, c) > 1:
                lead *= q ** (2 * (b + c - 2))
            self.assertEqual(schur(jet, layer.k)[0], lead)
        prev = -math.inf, math.inf
        for k in range(1, 5):
            params = [(a, j[: k + 1]) for a, j in data if a.k <= k]
            lo, hi = schur_bounds(q, F(1, 2), params)
            self.assertGreaterEqual(lo, prev[0] - 1e-12)
            self.assertLessEqual(hi, prev[1] + 1e-12)
            self.assertLess(lo, 1.078339121995568)
            self.assertGreater(hi, 1.078339123645479)
            prev = lo, hi


if __name__ == "__main__":
    unittest.main()
