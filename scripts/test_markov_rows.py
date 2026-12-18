import math
from fractions import Fraction as F
from itertools import product
import unittest

import numpy as np
import markov_rows as mr
import contour_rows as cr
from strip_bounds import bounds, half_log, magnetization


class RowTests(unittest.TestCase):
    def test_stationary_chain(self):
        for q, z in ((F(9, 16), F(1, 4)), (F(4, 21), F(1, 4))):
            u, l = mr.parameters(q, z, mr.rational_root)
            B = ((1 + l * u, (1 - l) * u), (1 - l, l + u))
            for s in product((0, 1), repeat=6):
                pairs = list(zip(s, s[1:]))
                val = (
                    u ** s[0] * math.prod(B[a][b] for a, b in pairs) / (1 + l * u) ** 5
                )
                target = z ** sum(s) * q ** sum(a != b for a, b in pairs)
                self.assertEqual(
                    val, target * mr.rational_root(u / z) ** (s[0] + s[-1])
                )

    def test_disk(self):
        for l in (0.01, 0.25, 0.9, 0.999):
            for u in (0.45 + 0.4j, -0.95, 0.033j):
                s = abs(u)
                T2 = 1 + (1 - math.sqrt(l)) ** 2 * (1 - s * s) / (4 * (1 - l) * s * s)
                b = 4 * l / (1 + math.sqrt(l)) ** 2
                w = np.sqrt(T2) * np.exp(2j * np.pi * np.arange(1024) / 1024)
                N = 1 - l + (l + u) * w
                D = 1 + l * u + (1 - l) * u * w
                self.assertLessEqual(max(abs(N / D) ** 2), 1 + b * (T2 - 1) + 1e-14)
                np.testing.assert_allclose(
                    abs(D) ** 2 - abs(N) ** 2,
                    l * abs(1 + u) ** 2 * (1 - T2)
                    + l * (1 - l) * (1 - s * s) * abs(1 - w) ** 2,
                    atol=1e-13,
                    rtol=0,
                )

    def test_coefficients(self):
        for l in (F(1, 7), F(4, 17)):
            for q in (F(1), F(4, 21), F(9, 16)):
                x = mr.coefficients(q, l, 4)
                self.assertEqual(x[1][0], l + (1 - l) ** 2 * q * q / (1 - l * q * q))
                self.assertEqual(
                    x[1][1], -2 * (1 - l) ** 2 * q * q / (1 - l * q * q) ** 2
                )
                self.assertEqual(
                    [tuple(t) for t in x],
                    [tuple(t) for t in mr.coefficients(q, l, 4, 6)],
                )
                if q == 1:
                    for k in range(1, 5):
                        self.assertEqual(
                            tuple(x[k]), (F((-1) ** (k + 1), k), 2 * (-1) ** k)
                        )

    def test_transfer_against_dense(self):
        m, q, l, u = 3, 0.54, 0.34, 0.042
        B = np.array([[1 + l * u, (1 - l) * u], [1 - l, l + u]])
        states = list(product((0, 1), repeat=m))
        T = np.array(
            [
                [
                    math.prod(B[x, y] for x, y in zip(a, b))
                    * q ** sum(x != y for x, y in zip(b, b[1:] + b[:1]))
                    for b in states
                ]
                for a in states
            ]
        )
        ev, vec = np.linalg.eig(T)
        j = np.argmax(ev.real)
        v, r = vec[:, j].real, np.linalg.inv(vec)[j].real
        values = sum(ac * u**k for k, ac in enumerate(mr.coefficients(q, l, 10, m)))
        self.assertAlmostEqual(values[0], math.log(ev[j].real) / m, 13)
        self.assertAlmostEqual(
            values[1], -2 * sum(x * y * sum(a) for x, y, a in zip(v, r, states)) / m, 13
        )

    def test_spin_sum(self):
        w, h = 3, 4
        hist = {}
        for s in product((0, 1), repeat=w * h):
            rows = [s[j * w : j * w + w] for j in range(h)]

            def walls(data):
                return (
                    sum(
                        abs(x - y)
                        for row in data
                        for x, y in zip((0,) + row, row + (0,))
                    )
                    // 2
                )

            key = sum(s), walls(rows), walls(zip(*rows))
            hist[key] = hist.get(key, 0) + 1
        self.assertEqual(hist, cr.counts(w, h, 2 * w * h))

    def test_mixed_difference(self):
        for n in (4, 5, 6):
            vals = {}
            for w, h in product((n, n + 1), repeat=2):
                for k, c in cr.connected(cr.counts(w, h, n), n).items():
                    vals[k] = vals.get(k, 0) + (-1) ** (w + h) * c
            self.assertEqual(cr.plane(n), {k: c for k, c in vals.items() if c})
        for l in (F(1, 7), F(4, 17)):
            x = cr.coefficients(l, 5)
            self.assertEqual(x[1], [2 * l, F(0)])
            self.assertEqual(x[2], [-l * l + (1 - l) ** 4, -2 * (1 - l) ** 4])

    def test_rational_certificates(self):
        for q in (F(9, 16), F(4, 21)):
            for z, n in ((F(1, 4), 5), (F(1, 16), 10)):
                if z == F(1, 4):
                    (a, b), (c, d) = mr.enclosure(q, q, z, n)
                else:
                    (a, b), (c, d) = cr.enclosure(q, z, n)
                cache = {}
                (lo, _), (_, hi) = bounds(9, q, z, bits=130, cache=cache)
                m1, m2 = magnetization(
                    9, q, z, pairs=7, ratio=F(257, 256), bits=130, cache=cache
                )
                self.assertTrue(
                    a < F(half_log(lo, False, 30)) <= F(half_log(hi, True, 30)) < b
                )
                self.assertTrue(c < m1 <= m2 < d)


if __name__ == "__main__":
    unittest.main()
