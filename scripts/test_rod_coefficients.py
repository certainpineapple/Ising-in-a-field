"""Finite rectangle, pole and coefficient checks for the directional expansions."""

from fractions import Fraction as F
from math import isqrt
from unittest import TestCase, main
from directional_inverse import generate, direct
from directional_sweep import coefficients
from rod_band import closed, isotropic, nested_value, subleading, leading
from rod_spectrum import solve
from rod_shapes import check as check_shapes
from rod_pressure import check as check_pressure, check_rectangles, expanded, four
from pressure_inverse import load_table


class Coefficients(TestCase):
    def test_rectangles(self):
        rows = generate(9)
        self.assertEqual(rows[6][3, 3], 28)
        self.assertEqual(2 * leading(3, 3, 0) - four(4) + four(3), 33)
        for n, row in enumerate(rows[2:], 2):
            for (i, j), v in row.items():
                a, b, d = n - j, n - i, i + j - n
                self.assertEqual(v, row[j, i])
                self.assertTrue(a >= 1 and b >= 1 and 0 <= d <= (a - 1) * (b - 1))
                if (a - 1) * (b - 1) - d <= a + b - 3:
                    self.assertEqual(closed(a, b, d), v)
        with self.assertRaises(ValueError):
            closed(3, 3, 0)

    def test_tensor(self):
        for n, u, v, p in ((5, 2, 9, 0), (11, 3, 7, 1000003), (8, 1, 4, 65537)):
            ref = direct(n, u, v)
            self.assertEqual(
                coefficients(n, u, v, p)[0], [a % p if p else a for a in ref]
            )

    def test_rational(self):
        s, r = F(2, 11), F(3, 7)
        a = solve(6, s, r)
        self.assertEqual(
            a[:4],
            [
                1 + r,
                1 / (1 - s),
                s / ((1 - s) ** 3 * (1 - s * r)),
                s
                * (1 + 2 * s + 2 * r * s + r * s * s)
                / ((1 - s) ** 5 * (1 - s * r) * (1 - s * r * r)),
            ],
        )
        self.assertEqual(a[:5], solve(4, s, r))

    def test_nested(self):
        for b in range(1, 13):
            for r in (F(2), F(3, 7), F(-3, 2)):
                self.assertEqual(subleading(b, r), nested_value(b, r))

    def test_inverse_shapes(self):
        self.assertEqual(check_shapes(7), 147)

    def test_pressure_shapes(self):
        self.assertEqual(check_pressure(8), (224, 118, 90))
        self.assertEqual(check_rectangles(11), (55, 15))
        self.assertEqual(
            [expanded(10, k) for k in range(9)],
            [1, 6, 22, 68, 187, 426, 914, 1728, 2978],
        )

    def test_isotropic(self):
        cnt = 0
        for n, row in enumerate(load_table()[3:], 3):
            for m in range(isqrt(4 * (n - 1) - 1) + 1, isqrt(4 * (n - 2) - 1) + 3):
                self.assertEqual(isotropic(n, n - m), row[n - m])
                cnt += 1
        self.assertEqual(cnt, 76)
        self.assertEqual(isotropic(10000, 9800), 5)
        self.assertEqual(isotropic(10000, 9799), 416675247712683556)


if __name__ == "__main__":
    main()
