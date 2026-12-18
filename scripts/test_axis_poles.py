"""Tests for the leading pole coefficients and the two exceptional blocks."""

from fractions import Fraction as F
from unittest import TestCase, main
import axis_poles as ap
import axis_walk as aw
import axis_exception as ax


class TestPoles(TestCase):
    def test_generic(self):
        for x in (5, 11):
            data = ap.check(8, x)
            self.assertTrue(all(z == 0 and not bad for d, z, bad in data))

    def test_walk(self):
        self.assertEqual(aw.test(9), 73)

    def test_special(self):
        self.assertEqual(ax.check(8), 15)
        self.assertEqual(ax.leading(4, 1, 3), [0, 1, -3, 19, -F(309, 2)])
        for x in (3, 5, 7):
            q = F(x + 1, x - 1)
            self.assertEqual(ax.leading(4, 2, x), [0, 0, q**2, -2 * q**3, -(q**4)])

    def test_symmetry(self):
        for k in (1, 2):
            d, B = ax.quantum(8, k, 5)
            for j, r in enumerate(B):
                for i, v in r.items():
                    self.assertEqual(B[i][j], v)
        for k, l in ((4, 2), (5, 3), (5, 4), (3, 3)):
            p = 65521
            x = pow(17, l, p)
            z = pow(17, (p - 1) // l - k, p)
            r = aw.initial(k, l, x, z, p)
            c = aw.local(k, l, x, z, p)
            for y in list(r):
                for w, t in aw.apply({y: 1}, c, p).items():
                    self.assertEqual(aw.apply({w: 1}, c, p)[y], t)

    def test_peak_identity(self):
        # Test the separation of the gap kernel by mixed differences.
        X, Z = F(2, 9), F(2, 5)

        def term(n, m):
            q = X * Z
            s = F()
            for c in range(1, max(n, m) + 1):
                a, b = max(0, n - c + 1), max(0, m - c + 1)
                h = max(a, b)
                s += sum(
                    q**j * (Z ** (-min(j, a) - min(j, b)) - 1) for j in range(1, h)
                )
                s += q**h * (Z ** (-a - b) - 1) / (1 - q)
            return s

        for n in range(1, 7):
            for m in range(1, 7):
                v = term(n, m) - term(n - 1, m) - term(n, m - 1) + term(n - 1, m - 1)
                C = X * (1 - Z) ** 2 / ((1 - X * Z) * (Z - X))
                self.assertEqual(
                    v, C * (X ** abs(n - m) - X ** max(n, m) * Z ** (-min(n, m)))
                )


if __name__ == "__main__":
    main()
