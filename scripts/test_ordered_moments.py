import unittest
from fractions import Fraction as F
from contour_area import lattice_counts as closed_counts
from ordered_moments import (
    sums,
    polynomial,
    eval_poly,
    bound_constants,
    amplitude,
    euler,
    QMAX,
    threshold,
    sufficient,
    widths,
    rho_upper,
    log2_example,
)


class OrderedTests(unittest.TestCase):
    def test_exact_grid_walks(self):
        # Direct walk DP with first step East; the final step cannot go West.
        steps = ((1, 0), (0, 1), (-1, 0), (0, -1))
        dp = {(1, 0, 0): 1}
        counts = dict(closed_counts(24))
        for n in range(2, 25):
            out = {}
            for (x, y, d), m in dp.items():
                for a, (dx, dy) in enumerate(steps):
                    if (d - a) % 4 != 2:
                        key = (x + dx, y + dy, a)
                        out[key] = out.get(key, 0) + m
            dp = out
            if not n % 2:
                self.assertEqual(
                    counts[n], 4 * sum(dp.get((0, 0, d), 0) for d in (0, 1, 3))
                )
        A, B = sums()
        self.assertLess(A, F(".092105"))
        self.assertLess(B, F(".057859"))
        self.assertLess(A, F(3, 32))
        self.assertLess(B, F(29, 500))
        self.assertLess(17 * B, 1)

    def test_perturbation(self):
        poly = polynomial()
        self.assertEqual(bound_constants(poly), (64, 1216, 12928))
        self.assertLess(QMAX**4, F(1, 105))
        extra = polynomial(((F(1, 5), 2), (F(3, 8), 2)))
        for p in (poly, extra):
            for D in (1, 2, 3, 19, 343):
                # Density perturbation Re[-2 L P] is a cosine polynomial.
                terms = {D + i: -2 * c * (D + i) / D for i, c in enumerate(p) if c}
                for sign in (-1, 1):
                    self.assertEqual(
                        sum(v * F(sign**i, 2 * i) for i, v in terms.items()), 0
                    )
                    self.assertEqual(sum(v * sign**i for i, v in terms.items()), 0)
                for x in (F(1, 100), F(1, 3), F(5, 6), F(999, 1000)):
                    for j in (2, 3):
                        v = sum(
                            (-2 * i) ** (j - 1) * c * x**i for i, c in terms.items()
                        )
                        self.assertLessEqual(
                            abs(v) * amplitude(QMAX, p), QMAX**4 * x / 2
                        )
        for x in (F(1, 5), F(3, 8)):
            self.assertEqual(eval_poly(extra, x), 0)
            self.assertEqual(eval_poly(euler(extra), x), 0)

    def test_all_larger_orders(self):
        for q, x, n in (
            (F(1, 17), F(121, 289), 7),
            (F(1, 4), F(1, 4), 17),
            (QMAX, F(1, 2), 36),
            (QMAX, F(9, 10), 289),
            (QMAX, F(49, 50), 1900),
        ):
            r = rho_upper(q, x)
            self.assertLess(r, x)
            self.assertLessEqual(
                (1 - r) ** 2 / r, (1 - x) ** 2 / (4 * x * q * q * (1 - q * q))
            )
            self.assertEqual(threshold(q, x), n)
            self.assertFalse(sufficient(q, x, n - 1))
            for k in (n, n + 1, n + 5):
                for l, u in widths(q, x, k).values():
                    self.assertTrue(0 < u < l)
        poly = polynomial(((F(1, 5), 2), (F(3, 8), 2)))
        self.assertEqual(threshold(F(1, 4), F(1, 4), poly), 29)

    def test_exact_physical_example(self):
        (pl, pu), (ml, mu) = widths(F(1, 4), F(1, 4), 20).values()
        self.assertGreater(pl, F("5.39e-21"))
        self.assertGreater(ml, F("2.22e-19"))
        self.assertLess(pu, F("1.04e-22"))
        self.assertLess(mu, F("2.08e-22"))
        p, m = log2_example().values()
        self.assertTrue(
            F("2.0804475576401501518510347")
            < p[0]
            < p[1]
            < F("2.0804475576401501518510394")
        )
        self.assertTrue(
            F(".9979261621991307880778698")
            < m[0]
            < m[1]
            < F(".9979261621991307880778892")
        )


if __name__ == "__main__":
    unittest.main()
