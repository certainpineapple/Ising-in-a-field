import math
from fractions import Fraction as F
import unittest
from directional_mass import axis, beta, cylinder, cylinder_error, direction
from cylinder_check import spectrum
from markov_rows import parameters, rational_root


class DirectionTests(unittest.TestCase):
    def test_axis_formula(self):
        for K in (0.02, 0.12, math.log(2) / 4, 0.28, 0.44, 0.6, 0.95):
            for H in (0.03, 0.28, 0.7, 1.0, 2.0, 3.0):
                q, r = math.exp(-2 * K), math.sqrt(-math.expm1(-4 * K))
                alpha, x = axis(K, H)
                self.assertAlmostEqual(alpha, 2 * (beta(q, x) + beta(r, H - x)), 12)
                self.assertAlmostEqual(alpha, direction(K, K, H, 0, 1), 12)
                self.assertGreaterEqual(alpha + 1e-12, 2 * beta(min(q, r), H))

    def test_direction_split(self):
        for K, L, H, a, b in (
            (0.1, 0.6, 0.5, 2, 1),
            (0.5, 0.8, 0.3, 1, 2),
            (0.25, 0.17, 1.0, 3, 1),
        ):
            q, s = math.exp(-2 * K), math.exp(-2 * L)
            r, t = math.sqrt(1 - q * q), math.sqrt(1 - s * s)
            best = direction(K, L, H, a, b)
            self.assertAlmostEqual(best, direction(L, K, H, b, -a), 12)

            def grid(x, y):
                return 2 * (
                    (a + b) * (H - x - y)
                    + max(b * beta(q, x), a * beta(r, x))
                    + max(a * beta(s, y), b * beta(t, y))
                )

            discrete = max(
                grid(H * i / 100, H * j / 100)
                for i in range(101)
                for j in range(101 - i)
            )
            self.assertTrue(discrete - 1e-12 <= best <= discrete + 0.002)

    def test_certificate(self):
        q, zx, b, c = F(16, 33), F(2, 17), F(3, 11), F(1, 8)
        self.assertEqual(c / (1 + c * c), q * b / (1 + b * b))
        U, _ = parameters(q, zx, rational_root)
        V = (b * b - c * c) / (1 - b * b * c * c)
        self.assertEqual(U * V, F(1, 512))
        self.assertEqual(
            cylinder_error(6, U, V), (F(1, 52248792551915520), F(1, 4354066045992960))
        )

    def test_cylinders(self):
        for K, H in (
            (0.15, 0.3),
            (0.17, 1.0),
            (0.35, 0.35),
            (0.52, 0.35),
            (0.62, 0.1),
            (1, 0.4),
        ):
            refp, refm, mass = spectrum(12, K, H)
            alpha, x = axis(K, H)
            self.assertLess(alpha, mass + 1e-10)
            for m in (3, 4, 5, 6):
                p, y, _ = spectrum(m, K, H)
                for split in (x, H / 2):
                    dp, dm = cylinder(K, H, m, split)
                    self.assertLessEqual(abs(p - refp), dp + 1e-13)
                    self.assertLessEqual(abs(refm - y), dm + 1e-13)


if __name__ == "__main__":
    unittest.main()
