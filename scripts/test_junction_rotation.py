import unittest
from fractions import Fraction as F
from itertools import product
import numpy as np

from brick_series import mul
from junction_rotation import parameters, states, local, coefficients, enclosure
from strip_bounds import bounds, half_log, magnetization


def spin_torus(q, z):
    """Direct 4 by 4 enumeration with integer monomial counts."""
    bits = ((np.arange(1 << 16)[:, None] >> np.arange(16)) & 1).reshape(-1, 4, 4)
    cuts = sum(
        np.count_nonzero(bits != np.roll(bits, 1, axis=i), axis=(1, 2)) for i in (1, 2)
    )
    downs = bits.sum(axis=(1, 2))
    hist = np.bincount(17 * cuts + downs)
    p, m = F(0), F(0)
    for i, n in enumerate(hist):
        j, k = divmod(i, 17)
        term = int(n) * q**j * z**k
        p, m = p + term, m + term * (16 - 2 * k)
    return p, m / (16 * p)


def rotation_torus(q, z):
    W, M0, table = local(q, z)
    A, R, t = parameters(q, z)
    arrangements = [((0, 0),) + choices for group, choices in states(1, 2, True)]
    poly = [F(0)] * 9
    mag = [F(0)] * 9
    for setting in product(*arrangements):
        flag = sum(x for x, k in setting)
        deg = sum(k for x, k in setting)
        p, m = mul(table[flag & 1023], table[flag >> 12])
        poly[deg] += p
        mag[deg] += m
    f = sum(v * R**j for j, v in enumerate(poly))
    g = sum(v * R**j for j, v in enumerate(mag))
    assert all(isinstance(v, F) for v in poly)
    return (W**2 * f / (1 + t * R) ** 4, M0 + g / (16 * f)), poly


class RotationJunctionTest(unittest.TestCase):
    def test_analytic_path(self):
        for q, z in [(F(1, 2), F(1, 2)), (F(1, 3), F(9, 10)), (F(3, 4), F(2, 7))]:
            A, R, t = parameters(q, z)
            self.assertTrue(0 < t < 1)
            self.assertTrue(R < A < z < 1)
            self.assertEqual((1 - t) * R / (1 + t * R), q * A)
            self.assertEqual(R * (t + R) / (1 + t * R), A * A)
            self.assertEqual(((1 - t) * R + R * (t + R)) / (1 + R), R)
            self.assertLess(R, A * (2 * q + A))
        self.assertEqual(parameters(F(1, 2), F(1, 2)), (F(2, 5), F(3, 10), F(5, 18)))

    def test_determinant(self):
        for t in (0.16, 0.5, 0.98):
            V = np.array([[np.sqrt(t), np.sqrt(1 - t)], [-np.sqrt(1 - t), np.sqrt(t)]])
            for X, Y in ((1.0, -1.0), (0.2 + 0.3j, -0.7 + 0.4j), (1j, 1j)):
                for u in (0.5, 0.05 + 0.9j, -0.8j):
                    G = 1 + t * u + (1 - t) * u * (X + Y) + u * (t + u) * X * Y
                    value = np.linalg.det(
                        np.eye(2) + u * np.diag([1, X]) @ V @ np.diag([1, Y]) @ V.T
                    )
                    self.assertAlmostEqual(abs(G - value), 0.0, 13)

    def test_physical_torus(self):
        for q, z in [(F(1, 2), F(1, 2)), (F(3, 7), F(9, 10)), (F(1, 8), F(1, 3))]:
            values, poly = rotation_torus(q, z)
            self.assertEqual(values, spin_torus(q, z))
            self.assertLessEqual(max(abs(np.roots(np.array(poly, float)))), 1 + 1.0e-9)

    def test_cut(self):
        a = coefficients(F(1, 2), F(1, 2), 2, limit=1)
        b = coefficients(F(1, 2), F(1, 2), 2, limit=3)
        self.assertEqual(a, b)
        self.assertTrue(all(isinstance(v, F) for pair in a[2] for v in pair))

    def test_physical_bounds(self):
        for q, z in ((F(1, 16), F(1, 16)), (F(1, 2), F(1, 2))):
            (a, b), (c, d) = enclosure(q, z, 3, limit=4)
            (lo, _), (_, hi) = bounds(8, q, z, bits=90)
            m1, m2 = magnetization(8, q, z, pairs=4, bits=90)
            self.assertTrue(
                a < F(half_log(lo, False, 24)) <= F(half_log(hi, True, 24)) < b
            )
            self.assertTrue(c < m1 <= m2 < d)


if __name__ == "__main__":
    unittest.main()
