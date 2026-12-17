"""Exact regression checks for the Laurent equation of state."""

from fractions import Fraction as F
from math import comb
import unittest
from corner_filter import cheb
from corner_values import saved, bounds as schur_bounds
from pressure_inverse import coefficients, direct, evalpoly, load_table, reverse
from inverse_bounds import bounds, cheb_max, sine_gap_squared, partial, tails
from inverse_zero import zero_field
from inverse_chi import checksum, chi_series, public_0_26


class Inversion(unittest.TestCase):
    def test_direct_and_reverse(self):
        q, a = saved()
        d = coefficients(load_table(), q * q)
        self.assertEqual(d, direct(a[:47]))
        self.assertEqual(reverse(d), list(a[:47]))

    def test_susceptibility(self):
        a = chi_series(load_table())
        self.assertEqual(checksum(a[:27]), public_0_26)
        self.assertEqual(a[46], 6139555263040186116)
        lo, hi = bounds(F(9, 10), 1)["chi"]
        self.assertLess(hi - lo, F(51, 10**23))
        self.assertTrue(lo <= evalpoly(a, F(1, 19)) <= hi)

    def test_bernstein(self):
        a = [F(4, 9), F(2, 3), F(-1), F(5, 4), F(-1, 4)]
        g = sine_gap_squared(F(3, 4))
        z = cheb_max(a, g)
        for j in range(101):
            v = -1 + (1 - g) * F(j, 50)
            self.assertLessEqual(sum(c * cheb(i, v) for i, c in enumerate(a)), z)

    def test_agrees_with_schur(self):
        q, c = saved()
        a = schur_bounds(q, F(1, 4), c)
        b = bounds(q, F(1, 2))
        for key in ["p", "M"]:
            self.assertLessEqual(max(a[key][0], b[key][0]), min(a[key][1], b[key][1]))

    def test_weak_nested(self):
        q, y = F(9, 10), F(999999, 10**6)
        a = bounds(q, y, refine=False)
        b = bounds(q, y)
        self.assertLess(b["M"][1] - b["M"][0], F(51, 10**29))
        self.assertTrue(a["M"][0] <= b["M"][0] <= b["M"][1] <= a["M"][1])
        self.assertLess(b["cap"], F(583004, 10**6))

    def test_signed_terms_and_endpoint(self):
        v = F(17, 21)
        d = [F(-3, 7), F(9, 19), F(2, 23), F(-3, 5)]
        pairs = [(x, x) for x in d]
        for delta in (True, False):
            for deriv in (True, False):
                exact = sum(
                    x * ((1 - v**m) if delta else v**m) * (m if deriv else 1)
                    for m, x in zip(range(1, 8, 2), d)
                )
                l, h = partial(v, pairs, delta, deriv, bits=13)
                self.assertTrue(l <= exact <= h)
        self.assertEqual(sine_gap_squared(F(1, 2)), 0)
        self.assertIsNone(tails(F(1), 46, F(1, 4), F(1))[1])
        self.assertNotIn("chi", bounds(F(1, 2), 1))

    def test_zero_field(self):
        for Y in (F(1, 100), F(3, 17), F(81, 100)):
            l, h = zero_field(Y, 12, 80)
            a, b = zero_field(Y, 140, 120)
            self.assertTrue(0 < l <= a <= b <= h <= 1 + Y)
        for j in range(1, 150):
            self.assertLessEqual((3 * j + 1) * comb(2 * j, j) ** 2, 16**j)


if __name__ == "__main__":
    unittest.main()
