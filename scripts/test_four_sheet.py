"""Finite checks for four replicas and covers. All algebraic checks use exact integers or rationals."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod, log
import unittest
import four_sheet_check as fc


@lru_cache(None)
def two_site_rows(alpha, beta):
    # Four spin copies at either of two vertices joined by three separate edges.
    vec = list(product((-1, 1), repeat=4))

    def row(x, y):
        def local(i):
            a = ((alpha >> i) & 1) + 2 * ((beta >> i) & 1)
            return sum(x[j] * y[j ^ a] for j in range(4))

        return local(0), local(1), local(2), sum(x), sum(y)

    return [row(x, y) for x, y in product(vec, repeat=2)]


def cover_derivative(degrees, alpha, beta):
    # Raw Taylor derivative at the origin, without factorial denominators.
    return sum(
        prod(a**b for a, b in zip(vals, degrees)) for vals in two_site_rows(alpha, beta)
    )


def rank_derivative(degrees):
    # Independent computation of the rank-two weight using binary solutions.
    counts = degrees[:3]
    h = degrees[3:]
    slots = [i for i, n in enumerate(counts) for _ in range(n)]
    n = len(slots)
    if any((n + j) % 2 for j in h):
        return 0
    result = F(0)
    for modes in product((0, 1), repeat=2):
        factor = F(16 * 16) * 2 ** sum(h)
        for t, j in zip(modes, h):
            factor *= F(2) ** (n + j - 3) if t else F(1, 2)
        solutions = []
        for s in product((0, 1), repeat=n):
            mult = 1
            for t, j in zip(modes, h):
                seq = s + (0,) * j
                if t:
                    mult *= sum(all(bit == u for bit in seq) for u in (0, 1))
                else:
                    mult *= int(sum(seq) % 2 == 0)
            image = sum(s[k] for k, x in enumerate(slots) if x == 0) % 2
            image += 2 * (sum(s[k] for k, x in enumerate(slots) if x == 1) % 2)
            solutions.extend([image] * mult)
        if len(set(solutions)) == 4:
            result += factor * len(solutions) ** 2
    return result


class TestFourSheet(unittest.TestCase):
    def test_vertex_moments(self):
        points = list(fc.vertex_spins())
        self.assertEqual(len(set(points)), 16)
        for exps in product(range(11), repeat=4):
            n = sum(exps)
            if n > 10:
                continue
            lhs = sum(prod(x**p for x, p in zip(u, exps)) for u in points)
            a = 0
            for i, p in enumerate(exps):
                if p % 2:
                    a ^= i
            rhs = (
                0 if n % 2 else 8 * (a == 0) + 2 ** (n + 1) * sum(p == n for p in exps)
            )
            self.assertEqual(lhs, rhs, exps)

    def test_two_site_taylor(self):
        positive = 0
        for d in product(range(3), repeat=5):
            f = lambda i, j: cover_derivative(d, i, j)
            r = f(0, 0) - f(1, 0) - f(2, 0) - f(3, 0) + 2 * f(1, 2)
            self.assertEqual(r, rank_derivative(d), d)
            self.assertGreaterEqual(r, 0)
            positive += r > 0
        self.assertGreater(positive, 0)
        self.assertGreater(rank_derivative((1, 1, 1, 1, 1)), 0)

    def test_gram(self):
        # Translation twists 0,1,2,3 on the two independent basic cycles.
        edges = ((0, 1, 1), (0, 1, 2), (0, 1, 1))
        h = (1, 2)

        def z(a, b):
            return fc.finite_lift(2, edges, h, a, b)

        den = z(0, 0)
        c = [[z(i, j) / den for i in range(4)] for j in range(4)]
        self.assertEqual(c, [list(row) for row in zip(*c)])
        a = c[0]
        self.assertGreater(1 - sum(a[1:]) + 2 * c[1][2], 0)
        for v in product((-1, 0, 1), repeat=4):
            self.assertGreaterEqual(
                sum(
                    v[i] * v[j] * (c[i][j] - a[i] * a[j])
                    for i, j in product(range(4), repeat=2)
                ),
                0,
            )

    def test_square_projection(self):
        for m in (3, 4):
            t = fc.lift_ratios(m, F(1, 2), F(1, 3))
            self.assertTrue(0 < t["rank2"] < 1)
            lo, hi = fc.ratio_interval(t)
            self.assertTrue(F(97, 100) < lo <= hi < F(98, 100))
            self.assertLess(hi - lo, F(1, 10**20))
            self.assertTrue(0 < t["w"] < F(1, 2))
            self.assertTrue(0 < t["v"] < F(1, 2))
            self.assertEqual(1 - 2 * t["w"], t["c"] / t["b"])
            self.assertEqual(t["rank2"], 1 - 2 * t["a"] - t["b"] + 2 * t["c"])
            self.assertLess(
                fc.lower(m, F(1, 2), F(1, 3)),
                log(2)
                + log(3) / 2
                + log(float(fc.integer_square(8, F(1, 2), F(1, 3)))) / 64,
            )


if __name__ == "__main__":
    unittest.main()
