"""Strip transfer, chain moments, signed tests and polynomial majorants."""

from fractions import Fraction as F
from math import comb
import unittest
from pressure_inverse import times, add, evalpoly, series_table, load_table
from chain_density import recover, low_bound, negative
from chain_exclusion import proof, exclusion, scaled_value
from matching_moments import moments
from contour_tail import geom
from chain_log import nodes, majorant, certify, expectation
from intervals import ln_bounds
from strip_shanks import open_strip, combine, build


class Chains(unittest.TestCase):
    def test_slope(self):
        self.assertGreater(low_bound(), F("0.29258"))
        B = load_table()[:14]
        raw = recover(B)
        self.assertEqual(raw[1:], series_table()[1:14])
        self.assertGreater(low_bound(13, table=raw, limit=25), F("0.4993"))

    def test_parseval(self):
        from contour_square import verify, square_bound

        a, b, d, e = verify()
        self.assertGreater(b - d - e, F(14, 100))
        h = square_bound(F(2), 7)
        self.assertTrue(all(x < y for x, y in zip(h, geom(F(2), 7))))
        self.assertEqual(a, series_table()[:37])

    def test_legendre(self):
        q = F(1, 4)
        a = [evalpoly(r, q * q) for r in series_table()[1:13]]
        # Build S(w)=1-sum a_j *(P_j+P_{j-1})(2w-1) independently.
        z = [F(1)]
        A, B = [F(0)], [F(1)]
        for j, c in enumerate(a, 1):
            z0 = times(B, [-(2 * j - 1), 2 * (2 * j - 1)])
            A, B = B, [v / j for v in add(z0, A, -(j - 1))]
            z = add(z, add(A, B), -c)
        d = moments(q, 12)
        for n in range(1, 13):
            s = sum(v * n / (n + i) for i, v in enumerate(z))
            self.assertEqual(s, d[n] * 4**n / comb(2 * n, n))

    def test_exclusion(self):
        k, v = negative()
        self.assertEqual(k, 6)
        self.assertTrue(F("-1.717e-29") < v < F("-1.716e-29"))
        self.assertTrue(proof(7)[1] < F(3, 4))
        self.assertTrue(proof(16)[1] < F("0.58946"))
        P = exclusion(6)
        self.assertLess(scaled_value(P, F(19, 81)), 0)

    def test_hermite(self):
        p = majorant()
        self.assertEqual(len(p), 47)
        self.assertGreaterEqual(evalpoly(p, 1), 0)
        for i in nodes:
            r = F(i, 10**10)
            self.assertGreater(evalpoly(p, r), ln_bounds(r, 150)[1])
        g, s, n = certify()
        self.assertTrue(g > F("5.33e-9") and s > F("9.36e-5") and n == 64)
        self.assertRaises(ValueError, majorant, [2, 1])
        self.assertRaises(ValueError, majorant, [1, 1])
        self.assertRaises(ValueError, majorant, [0, 2])
        q = F(4, 7)
        m = moments(q)
        self.assertEqual(
            evalpoly(expectation(p), q * q),
            sum(x * y * 4**j / comb(2 * j, j) for j, (x, y) in enumerate(zip(p, m))),
        )

    def test_strips(self):
        for s in (2, 3, 4, 5):
            D = 2 * s + 3
            a = build(s, D)
            self.assertEqual(combine(s, a), series_table()[: D + 1])
            self.assertRaises(ValueError, combine, s, a, D + 1)
            self.assertRaises(ValueError, combine, s, a[:3], D)
        for l in [3, 4, 5]:
            for k, p in enumerate(open_strip(l, 3), 2):
                sites = [
                    (r, t)
                    for r in range(1, l)
                    for t in range(1, 2 * k)
                    if (r + t) % 2 == 0
                ]
                raw = [[0] * (2 * j + 1) for j in range(4)]
                for mask in range(1 << len(sites)):
                    S = {u for i, u in enumerate(sites) if mask & (1 << i)}
                    j = len(S)
                    if j > 3:
                        continue
                    e = sum((r + 1, t + d) in S for r, t in S for d in (-1, 1))
                    raw[j][2 * j - e] += 1
                self.assertEqual(raw, p)


if __name__ == "__main__":
    unittest.main()
