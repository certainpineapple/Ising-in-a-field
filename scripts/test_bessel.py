import unittest
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, factorial
from bessel_check import (
    asymptotic,
    primary_word_count,
    bessel_bounds,
    coefficients,
    ratio_coeff,
    direct,
)
from bessel_three import plane_series, prediction


class TestBessel(unittest.TestCase):
    def test_primary_words(self):
        for m in (4, 7, 9):
            for k in (0, 1, 2, 3):
                words = list(combinations_with_replacement(range(m + 1), k))
                count = sum(
                    not ((0 in a and 0 in b) or (m in a and m in b))
                    for a, b in product(words, repeat=2)
                )
                self.assertEqual(count, primary_word_count(m, k))

    def test_projection(self):
        for rank, generators in enumerate(((), (3,), (1, 2))):
            check = lambda x: all((x & v).bit_count() % 2 == 0 for v in generators)
            self.assertEqual(
                1 - sum(map(check, (1, 2, 3))) + 2 * int(rank == 0), int(rank == 2)
            )

    def test_first_coefficients(self):
        for m, q in ((3, F(1, 2)), (3, F(2, 3)), (4, F(1, 2))):
            u = 1 / q**2 - 1
            c = coefficients(m, q, 2, True)
            self.assertEqual(c[0], (0, 1))
            f1 = ((m - 1) ** 2 + 2 * (1 + F(1, 3 * m)) / u) / m**2
            g1 = 1 + (10 - 6 / u) / m + (-7 + 4 * u - 2 / u) / m**2
            self.assertEqual(c[1], (f1, g1))
            self.assertEqual(ratio_coeff(c), [0, f1, c[2][0] - g1 * f1])
            if q == F(1, 2):
                f2, g2 = {
                    3: (F(10577, 2916), F(37591, 2916)),
                    4: (F(1897, 1152), F(13747, 2304)),
                }[m]
                self.assertEqual(c[2], (f2, g2))

    def test_no_temperature_in_first_ratio_correction(self):
        for q in (F(1, 2), F(2, 3), F(24, 25)):
            out = []
            for k in range(12):
                (a, b), (c, d) = asymptotic(k, q)
                # 1 - F/G has numerator G-F and denominator G
                self.assertEqual(c - a, int(k == 0))
                self.assertEqual(d - b, (12 - 6 / (1 / q**2 - 1)) * int(k == 1))
                v = d - (12 - 6 / (1 / q**2 - 1)) * k * k * c
                out.append(v)
            self.assertEqual(
                out, [F(k - 3 * k * k, factorial(k) ** 2) for k in range(12)]
            )

    def test_ratio(self):
        (lo, hi), (a, b) = direct(3, F(1, 2), F(1))
        self.assertTrue(F("-0.0877625001") < lo <= hi < F("-0.0877625000"))
        self.assertTrue(F("0.5613237201") < a <= b < F("0.5613237202"))
        self.assertEqual(bessel_bounds(F(0)), (1, 1))

    def test_plane(self):
        for q in (F(1, 2), F(2, 3)):
            u = 1 / q**2 - 1
            for m in (2, 3, 4):
                t = plane_series(m, 0, q, 1)
                self.assertEqual(
                    t, [1, 1 + (10 - 6 / u) / m + (4 + 2 * u - 4 / u) / m**2]
                )
            for h in (0, 1, 2, 3):
                m = 3
                self.assertEqual(plane_series(m, h, q, 0), [F(comb(m + h, h), m**h)])

    def test_larger_rectangle(self):
        for h in (0, 1):
            v = plane_series(2, h, F(2, 3), 1)
            self.assertEqual(v, plane_series(2, h, F(2, 3), 1, pad=2))
        self.assertEqual(
            plane_series(3, 1, F(1, 2), 2), [F(4, 3), F(161, 27), F(33947, 2187)]
        )

    def test_shifted_bessel(self):
        for h, k in product(range(5), range(12)):
            c, b = prediction(h, F(1, 2), k)
            self.assertEqual(c, F(comb(k + h, h) * factorial(h), factorial(k + h) ** 2))
            self.assertEqual(
                b, (k * (k + 1) + (k + h) * (k + h + 1)) * c / 2 + 6 * k * (k + h) * c
            )


if __name__ == "__main__":
    unittest.main()
