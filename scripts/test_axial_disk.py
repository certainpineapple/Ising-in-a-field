import math
import unittest
from fractions import Fraction as F

from axial_disk import (
    box,
    endpoint,
    merged,
    physical,
    exp_zero,
    field_table,
    anchor_weights,
    jets,
    subtract,
    interval,
    reduce_jets,
)
from axial_bounds import enclose
from two_temperatures import data
from strip_bounds import bounds, magnetization, half_log


EXAMPLES = (
    (F(-1, 3), F(4, 5)),
    (F(-1, 5), F(4, 13)),
    (F(1, 5), F(4, 13)),
    (F(-5, 12), F(4, 9)),
    (F(5, 12), F(4, 9)),
)


class AxialTests(unittest.TestCase):
    def test_factor_and_disks(self):
        for b, x in EXAMPLES:
            y, rho = physical(b, x)
            q, r = math.sqrt(y), math.sqrt(1 - y)
            h = -math.log(x) / 2
            factor = math.asinh(math.sinh(2 * h) / (2 * q * r))
            self.assertAlmostEqual(float(rho), math.exp(-2 * factor), 13)
            for c in (q, r, 2 * q * r):
                self.assertLess(float(rho), math.exp(-2 * math.asinh(math.sinh(h) / c)))
            mj, rj = jets(b, y, 4)
            ab = anchor_weights(b, y)
            for j in (mj, [(s, subtract(v, s, ab)) for s, v in rj]):
                a, d = interval(reduce_jets(j), x)
                self.assertTrue(
                    0 < a <= d and d * (1 - rho**5) ** 2 <= a * (1 + rho**5) ** 2
                )

    def test_order_four_support(self):
        for b, x in EXAMPLES:
            y, _ = physical(b, x)
            for hot in (False, True):
                v = endpoint(b, y, 4, hot, 5)
                self.assertEqual(v, endpoint(b, y, 4, hot, 6))
                a = endpoint(b, y, 4, hot, 4)
                self.assertNotEqual(v, a)
                self.assertEqual([j[:-1] for j in a[1:]], [j[:-1] for j in v[1:]])

    def test_merged(self):
        n = 3
        for Y in (F(1, 3), F(1, 2), F(1)):
            a, m, r = merged(Y, n)
            self.assertEqual((a, m, r), endpoint(0, Y, 2 * n + 1, False))
            self.assertEqual(field_table(7, Y, F(1, 2)), field_table(7, F(1, 2), Y))
        coeff = [F(0)] + [
            sum(v * F(1, 2) ** d for d, v in enumerate(row))
            for row in data(7)[1].values()
        ]
        self.assertEqual(coeff, field_table(7, F(1, 2), F(1, 2)))
        self.assertEqual(
            merged(F(1, 2), n)[1], [F(1)] + [-2 * j * coeff[j] for j in range(1, 8)]
        )
        self.assertEqual(
            merged(F(1, 2), n)[2],
            exp_zero(
                [
                    2 * x + (F(2, j) if j and not j % 2 else 0)
                    for j, x in enumerate(coeff)
                ]
            ),
        )

    def test_strips(self):
        for b, x in EXAMPLES:
            y, _ = physical(b, x)
            d = 1 << 55
            l = F(math.isqrt((y * d * d) // 1), d)
            u = l + F(1, d)
            a = box(b, x, 4)
            z = []
            for i, q in enumerate((u, l)):
                cache = {}
                p = F(half_log(bounds(9, q, x, bits=104, cache=cache)[i][i], i, 27))
                m = magnetization(
                    9, q, x, pairs=4, ratio=F(257, 256), bits=104, cache=cache
                )[i]
                z.append([p, m])
            for (l, d), (u, v) in zip(a, zip(*z)):
                self.assertTrue(l < u < v < d)

    def test_decimal_and_anisotropy(self):
        p, m = enclose("1", "0.4", 3, bits=26)
        self.assertTrue(p[0] < F("2.40015322191") < p[1])
        self.assertTrue(m[0] < F(".99968843565") < m[1])
        self.assertEqual(enclose("1", "-0.4", 3, bits=26), (p, (-m[1], -m[0])))
        a = enclose(".44", ".25", 3, ".7", bits=24)
        b = enclose(".7", ".25", 3, ".44", bits=24)
        for (l, u), (s, t) in zip(a, b):
            self.assertLess(max(l, s), min(u, t))


if __name__ == "__main__":
    unittest.main()
