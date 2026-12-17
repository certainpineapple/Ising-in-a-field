"""Tests of the two-variable moment problem. No previously computed Ising data."""

from fractions import Fraction as Q
from math import comb
from unittest import TestCase, main
from spectral_region import sharp, quadratic


def normalized(nodes, weights, n):
    return [
        sum(w * c**j for w, c in zip(weights, nodes)) * Q(4**j, comb(2 * j, j))
        for j in range(n + 1)
    ]


class TestRegion(TestCase):
    def test_atoms(self):
        for b in (Q(1), Q(3, 4)):
            nodes = [b * j / 10 for j in range(11)]
            wt = [Q(j + 1, 66) for j in range(11)]
            for n in range(1, 10):
                d = normalized(nodes, wt, n)
                for t in (Q(1, 10), Q(2, 5), Q(4, 5)):
                    x = 1 - t * t
                    (l, h), (p, q), lo, hi = sharp(d, t, b)
                    u = sum(w / (1 - x * c) for w, c in zip(wt, nodes))
                    v = sum(w / (1 - x * c) ** 2 for w, c in zip(wt, nodes))
                    chi = (2 - x) * u - 2 * (1 - x) * v
                    self.assertTrue(l <= u <= h and p <= chi <= q)
                    self.assertTrue(quadratic(lo, u) <= v <= quadratic(hi, u))
                    for z in (l, h):
                        self.assertEqual(quadratic(lo, z), quadratic(hi, z))
                    for i in range(11):
                        z = (l * i + (10 - i) * h) / 10
                        for poly in (lo, hi):
                            self.assertTrue(
                                p <= (2 - x) * z - 2 * (1 - x) * quadratic(poly, z) <= q
                            )

    def test_one_moment(self):
        for t in (Q(1, 9), Q(3, 4)):
            for b in (Q(1), Q(2, 3)):
                for mean in (b / 7, 2 * b / 5, 5 * b / 6):
                    (l, h), _, _, _ = sharp([Q(1), 2 * mean], t, b)
                    x = 1 - t * t
                    self.assertEqual(l, 1 / (1 - mean * x))
                    self.assertEqual(h, 1 - mean / b + mean / b / (1 - b * x))

    def test_critical_like_grid(self):
        nodes = [Q(2 * j + 1, 60) for j in range(30)]
        w = [Q(1, 30)] * 30
        d = normalized(nodes, w, 14)
        old = None
        for n in range(1, 15):
            new = sharp(d[: n + 1], Q(1, 16))[:2]
            if old:
                for (l, h), (a, b) in zip(old, new):
                    self.assertTrue(l <= a <= b <= h)
            old = new


if __name__ == "__main__":
    main()
