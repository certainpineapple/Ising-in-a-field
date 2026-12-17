"""Finite checks of the two quadrature rules and outward integration."""

import unittest
from fractions import Fraction as F
from unittest.mock import patch
from pressure_inverse import add, times, load_table
from inverse_bounds import bounds
from inverse_generate import generate
from intervals import ln_bounds
from corner_values import saved, bounds as schur
from positive_spectrum import rule, value, integral, Spectral, check_interior


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


class Spectrum(unittest.TestCase):
    def test_finite_measure(self):
        b = F(3, 4)
        z = [F(i, 32) for i in range(25)]
        a = [sum(u**j for u in z) / len(z) for j in range(18)]
        for n in range(1, 17):
            L, H = [rule(a[: n + 1], b, c) for c in [False, True]]
            old = 0
            for x in (F(1, 8), F(1, 3), F(3, 4), F(1)):
                t = sum(1 / (1 - x * u) for u in z) / len(z)
                r, s = value(L, x), value(H, x)
                self.assertTrue(r < t < s)
                self.assertGreater(s / r, old)
                old = s / r

    def test_quadrature_integral(self):
        z = [F(0), F(3, 7), F(9, 10), F(99, 100)]
        w = [F(1, 5), F(1, 7), F(1, 9), F(1) - F(1, 5) - F(1, 7) - F(1, 9)]
        Q = [F(1)]
        P = [F(0)]
        for v in z:
            Q = times(Q, [F(1), -v])
        for i, c in enumerate(w):
            p = [c]
            for j, v in enumerate(z):
                if i != j:
                    p = times(p, [F(1), -v])
            P = add(P, p)
        for l, r in [(F(0), F(1)), (F(1, 3), F(2, 3)), (F(991, 1000), F(1))]:
            low, high = integral((P, Q), l, r, max(z), 122)
            exact = [ln_bounds((1 - l * v) / (1 - r * v), 160) for v in z]
            x, y = [sum(c * u[i] for c, u in zip(w, exact)) for i in (0, 1)]
            self.assertTrue(low <= x <= y <= high)
            self.assertLess(high - low, F(1, 2**118))

    def test_no_input(self):
        q = F(4, 5)
        with patch(
            "pathlib.Path.read_text", side_effect=AssertionError("unexpected file")
        ):
            B = generate(5)

            S = Spectral(q, 5, b=1, table=B)
            x = S.solve(F(1, 3))
        self.assertEqual(B[1:], load_table()[1:6])
        t = bounds(q, F(1, 3))
        self.assertTrue(all(overlap(x[k], t[k]) for k in ("p", "M", "dp")))

    def test_global(self):
        q = F(9, 10)
        S = Spectral(q)
        self.assertLess(S.relative(), F("1.689e-38"))
        self.assertTrue(overlap(S.solve(1)["chi"], bounds(q, 1)["chi"]))
        for x in (F(1, 4), F(11, 12), F(999999, 10**6)):
            self.assertEqual(S.relative(x), value(S.hi, x) / value(S.lo, x) - 1)
            self.assertLess(S.relative(x), S.relative())

    def test_anchors(self):
        q, a = saved()
        S = Spectral(q)
        r = S.solve(F(1, 2), 160)
        x = schur(q, F(1, 4), a)
        self.assertTrue(all(overlap(r[k], x[k]) for k in ("p", "M")))
        self.assertLess(r["p"][1] - r["p"][0], F("1.88e-30"))
        self.assertLess(r["M"][1] - r["M"][0], F("1.77e-28"))

    def test_boundary(self):
        self.assertRaises(ArithmeticError, check_interior, [1, 0], F(1))
        self.assertRaises(ArithmeticError, check_interior, [1, F(1, 2), F(1, 2)], F(1))
        self.assertRaises(ArithmeticError, check_interior, [1, F(1, 3), F(1, 9)], F(1))
        self.assertRaises(
            ArithmeticError, check_interior, [1, F(1, 2), F(1, 4), F(1, 8)], F(1)
        )
        check_interior([1, F(1, 2), F(1, 3), F(1, 4)], F(1))
        S = Spectral(F(1, 2), 2, b=1)
        self.assertRaises(ValueError, S.relative)
        self.assertRaises(ValueError, S.solve, 1)
        self.assertRaises(ValueError, S.relative, -1)
        self.assertRaises(ValueError, integral, S.hi, 0, 1, 1)


if __name__ == "__main__":
    unittest.main()
