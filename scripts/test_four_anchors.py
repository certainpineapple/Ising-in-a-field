import unittest
from fractions import Fraction as F
from math import comb
from four_anchors import imaginary_square, known, pressure, convert, residues
from thermal_schur import input_jets, interval, reduce_jets, bound
from two_temperatures import physical


class AnchorTests(unittest.TestCase):
    def test_pair_identity(self):
        for u, v in ((F(1, 2), -F(1, 5)), (F(2, 11), -F(3, 7))):
            w = (1 - u) * (1 - v) / 2, (1 + u) * (1 + v) / 2, -u * v / 2
            self.assertTrue(all(x > 0 for x in w))
            self.assertEqual(w[0] + w[1] + 2 * w[2], 1)
            for s in (F(-3, 4), F(0), F(1, 5), F(3, 4)):
                self.assertEqual(
                    known(s, w) * (1 - s**4),
                    (1 - 2 * u * s + s * s) * (1 - 2 * v * s + s * s),
                )

    def test_imaginary_series(self):
        a, b = imaginary_square()
        self.assertTrue(
            F(".700370090507617633169089") < a <= b < F(".700370090507617633169090")
        )
        # Independent exact Taylor bounds using the binomial formula, not its recurrence.
        z = sum(
            F(comb(2 * j, j) ** 2, 4 * j) * F(2, 9) ** (2 * j) for j in range(1, 53)
        )
        v = F(8, 9) ** 2
        tail = v**53 / (4 * 53 * (1 - v))

        def partial(x, n):
            r = F(1)
            for j in range(n, 0, -1):
                r = 1 - r * x / j
            return 3 * r / 4

        self.assertLessEqual(partial(z + tail, 11), a)
        self.assertLessEqual(b, partial(z, 12))
        for v in (0, 1):
            self.assertRaises(ValueError, imaginary_square, v)

    def test_fixed_and_sharp_width(self):
        for b, w in ((-F(1, 3), F(3, 5)), (F(3, 28), F(8, 27)), (F(0), F(1, 2))):
            n = 6
            _, t = physical(b, w)
            z = t ** (n + 1)
            weights = residues(b, 2048, 88)
            jets = convert(input_jets(b, n)[1], weights)
            lo, hi = interval(reduce_jets(jets), w)
            self.assertTrue(hi * (1 - z) ** 2 <= lo * (1 + z) ** 2)
            m, M = bound(b, w, n)[0]
            self.assertLessEqual(min(1, M) - m, 4 * z / (1 + z) ** 2)
            fixed = pressure(b, w, n, terms=2048, bits=88)
            exact = pressure(b, w, n, terms=2048, bits=88, fixed=0)
            self.assertTrue(fixed[0] <= exact[0] <= exact[1] <= fixed[1])


if __name__ == "__main__":
    unittest.main()
