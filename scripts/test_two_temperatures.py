import math
from fractions import Fraction as F
from itertools import product
import unittest
import numpy as np

from contour_rows import plane
from two_temperatures import data, low, recover, parameter, physical, evaluate
from strip_bounds import bounds, half_log, magnetization
from thermal_schur import bound, physical_box, interval, reduce_jets, zero_field
from temperature_bounds import from_couplings, from_activities
from weak_thermal import weak


class TwoEndTests(unittest.TestCase):
    def test_packed(self):
        for n in (2, 3, 5, 8, 10, 12):
            table = {}
            for (a, i, j), v in plane(n).items():
                table[a, i + j] = table.get((a, i + j), F(0)) + F(v, a)
            self.assertEqual({k: v for k, v in table.items() if v}, low(n))

    def test_reconstruction(self):
        g, field, h = data(8)
        self.assertEqual(
            recover({k: v for k, v in g.items() if k[0] >= k[1]}, 8), (field, h)
        )
        large = low(16)
        for a, row in field.items():
            for d, v in enumerate(row):
                self.assertEqual(v, large.get((a, d), 0))
        self.assertEqual(h[1, 1], 2)
        self.assertEqual(h[2, 2], -7)
        self.assertEqual(h[3, 3], F(116, 3))

    def test_square_spectrum(self):
        for b, w in ((F(1, 3), F(3, 5)), (F(-7, 11), F(11, 17)), (F(0), F(1, 2))):
            y, t = physical(b, w)
            self.assertEqual(b, parameter(y, w))
            A = math.sqrt(w) * (math.sqrt(y) + 1j * math.sqrt(1 - y))
            z = (A * A - float(b)) / (1 - float(b) * A * A)
            self.assertLess(abs(z.real), 2e-14)
            self.assertAlmostEqual(abs(z) ** 2, float(t), 13)
            self.assertAlmostEqual(
                float(t),
                math.exp(
                    -2
                    * math.asinh(math.sinh(-math.log(w)) / (2 * math.sqrt(y * (1 - y))))
                ),
                13,
            )

    def test_torus(self):
        # Nine spins, eighteen edges. No Markov or contour recursion.
        hist = {}
        for s in product((0, 1), repeat=9):
            wall = sum(
                s[i] != s[j]
                for i in range(9)
                for j in ((i + 3) % 9, 3 * (i // 3) + (i + 1) % 3)
            )
            k = sum(s), wall // 2
            hist[k] = hist.get(k, 0) + 1
        for b in (F(-1, 4), F(2, 3), F(0)):
            P = np.array([F(0)] * 19, object)
            J = np.array(
                [b / (2 * (1 + b * b)), F(1, 2), b / (2 * (1 + b * b))], object
            )
            for (a, d), c in hist.items():
                v = np.array([F(c)], object)
                for _ in range(d):
                    v = np.convolve(v, J)
                P[2 * a - d : 2 * a + d + 1] += v
            self.assertEqual(list(P), list(P[::-1]))
            self.assertLess(
                max(abs(abs(z) - 1) for z in np.roots(P.astype(float))), 1e-8
            )
            w = F(7, 8)
            y, t = physical(b, w)
            self.assertEqual(
                sum(x * w**i for i, x in enumerate(P)),
                sum(c * w ** (2 * a) * y**d for (a, d), c in hist.items()),
            )

    def test_schur_fixed(self):
        for b, w in ((F(-7, 11), F(11, 17)), (F(3, 28), F(8, 27)), (F(0), F(1, 2))):
            for terms in (0, 4096):
                exact = bound(b, w, 9, terms)
                other = bound(b, w, 9, terms, fixed=80)
                t = physical(b, w)[1] ** 10
                for (a, d), (l, h) in zip(other, exact):
                    self.assertTrue(a <= l <= h <= d)
                    self.assertTrue(h * (1 - t) ** 2 <= l * (1 + t) ** 2)
                    self.assertLess(d - a - (h - l), F(1, 2**68))

    def test_exact_termination(self):
        for k in (1, -1):
            w = F(3, 5)
            v = (1 + k * w) / (1 - k * w)
            self.assertEqual(
                interval(reduce_jets([(F(0), [F(1), F(2 * k)])]), w), (v, v)
            )

    def test_strips(self):
        for q, w in (
            (F(1, 17), F(11, 17)),
            (F(9, 20), F(1, 4)),
            (F(5, 6), F(8, 27)),
            (F(2, 5), F(3, 5)),
        ):
            b = parameter(q * q, w)
            cache = {}
            (lo, _), (_, hi) = bounds(9, q, w * w, bits=125, cache=cache)
            u, v = magnetization(
                9, q, w * w, pairs=6, ratio=F(257, 256), bits=125, cache=cache
            )
            for (l, h), (a, d) in (
                evaluate(b, w, 9),
                physical_box(b, w, 9, terms=2048),
            ):
                self.assertTrue(
                    l < F(half_log(lo, False, 29)) <= F(half_log(hi, True, 29)) < h
                )
                self.assertTrue(a < u <= v < d)

    def test_input_and_weak_field(self):
        p, m = from_couplings("1", "0.4", 7, 42)
        self.assertEqual(from_couplings("1", "-0.4", 7, 42), (p, (-m[1], -m[0])))
        c = from_activities(F(1, 2), F(1, 4), 7)
        self.assertEqual(c, evaluate(0, F(1, 2), 7, bits=110))
        zero, boxes, (p, m) = weak(".44", ".01", ".20", ".28", 10)
        self.assertTrue(F(".928727") < zero[0] < zero[1] < F(".928731"))
        self.assertTrue(F(".931") < p[0] < F(".93590") < F(".93622") < p[1] < F(".938"))
        self.assertTrue(F(".458") < m[0] < m[1] < F(".886"))


if __name__ == "__main__":
    unittest.main()
