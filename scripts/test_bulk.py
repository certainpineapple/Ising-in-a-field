"""Small exact checks of covariance loss and shifted renewal arithmetic.

The graph and the discrete example are finite. These checks make no
inference about spectral endpoints, infinite-volume decay or summability.
"""

from fractions import Fraction as F
from itertools import combinations
import unittest


class Box:
    """Plus exterior. Bits in a configuration denote minus spins."""

    def __init__(self, width=4, height=3, q=F(3, 5), x=F(5, 8)):
        n = width * height
        self.n = n
        edges = []
        for i in range(n):
            if i % width:
                edges.append((1 << i) | (1 << (i - 1)))
            if i >= width:
                edges.append((1 << i) | (1 << (i - width)))
        self.weights = []
        for mask in range(1 << n):
            k = mask.bit_count()
            bonds = 4 * k - 2 * sum((mask & e) == e for e in edges)
            self.weights.append(
                x.numerator**k
                * x.denominator ** (n - k)
                * q.numerator**bonds
                * q.denominator ** (4 * n - bonds)
            )
        self.z = {0: sum(self.weights)}
        self.eps = (
            4 * (1 - q * q) * x**2 * q**6 / (1 + x * x * q**6 + 2 * x * q**4) ** 2
        )

    def pin(self, mask):
        if mask not in self.z:
            self.z[mask] = sum(w for i, w in enumerate(self.weights) if not i & mask)
        return self.z[mask]

    def moment(self, pins, *sites):
        mask = pins
        for i in sites:
            mask |= 1 << i
        return F(self.pin(mask), self.pin(pins))

    def cov(self, pins, i, j):
        return self.moment(pins, i, j) - self.moment(pins, i) * self.moment(pins, j)


class Checks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.box = Box()

    def test_pair_and_chain(self):
        B = self.box
        for pins in [0, 2, 6, 1 << 10]:
            free = [i for i in range(12) if not pins & (1 << i)]
            for i, j in combinations(free, 2):
                d = B.cov(pins, i, j)
                self.assertGreaterEqual(d, 0)
                if j == i + 4 or (j == i + 1 and j % 4):
                    self.assertGreaterEqual(4 * d, B.eps)
                for k in set(free) - {i, j}:
                    self.assertGreaterEqual(
                        d * B.cov(pins, k, k), B.cov(pins, i, k) * B.cov(pins, k, j)
                    )

    def test_increment(self):
        B = self.box
        pins = 0
        loss = 0
        for k in [1, 2]:
            a, b, c = B.moment(pins, 0), B.moment(pins, 3), B.moment(pins, k)
            third = (
                B.moment(pins, 0, 3, k)
                - a * B.moment(pins, 3, k)
                - b * B.moment(pins, 0, k)
                - c * B.moment(pins, 0, 3)
                + 2 * a * b * c
            )
            self.assertLessEqual(third, 0)
            prod = B.cov(pins, 0, k) * B.cov(pins, k, 3)
            drop = B.cov(pins, 0, 3) - B.cov(pins | (1 << k), 0, 3)
            self.assertEqual(drop, -third / c + prod / (c * c))
            self.assertGreaterEqual(drop, prod)
            loss += drop
            pins |= 1 << k
        self.assertEqual(loss + B.cov(pins, 0, 3), B.cov(0, 0, 3))
        self.assertGreaterEqual(B.cov(pins, 0, 3), B.eps**2 * B.cov(15, 4, 7))
        self.assertLessEqual(B.cov(pins, 0, 3), B.cov(0, 0, 3))

    def test_conditional_product(self):
        B = self.box
        u = [B.moment(0, *range(j)) for j in range(5)]
        r = [v / w for v, w in zip(u[1:], u)]
        self.assertEqual(u[-1], r[0] * r[1] * r[2] * r[3])
        # The finite rectangle is not translation invariant along its edge.
        # Compute the two endpoint marginals separately.
        left = B.moment(6, 0)
        right = B.moment(6, 3)
        self.assertEqual(B.cov(6, 0, 3), B.moment(6, 0, 3) - left * right)
        self.assertEqual(left, right)
        self.assertEqual(B.moment(6, 0, 3), u[4] / B.moment(0, 1, 2))

    def test_formal_shift(self):
        # A discrete measure checks the finite coefficient identity.
        # It does not satisfy the infinite-support conclusion for the Ising model.
        atoms = [(F(1), F(1, 2)), (F(1, 3), F(1, 3)), (F(1, 5), F(1, 6))]
        b = F(4, 5)
        m = [sum(p * s**j for s, p in atoms) for j in range(20)]
        for shift in [0, 1, 5]:
            v = [b**j * m[j + shift] / m[shift] for j in range(13)]
            g = [F(0)]
            d = [F(0)] + [
                (m[shift + j] - m[shift + j + 1]) / m[shift] for j in range(12)
            ]
            for n in range(1, 13):
                t = v[n] - sum(g[i] * v[n - i] for i in range(1, n))
                g.append(t)
                self.assertGreater(t, 0)
                # (1-D(w)) F(Jw) = w-D(w).
                self.assertEqual(
                    sum(
                        (int(i == 0) - d[i]) * g[n - i] / b ** (n - i)
                        for i in range(n + 1)
                    ),
                    int(n == 1) - d[n],
                )
                if n >= 4:
                    self.assertGreaterEqual(g[n] * g[n - 2], g[n - 1] ** 2)


if __name__ == "__main__":
    unittest.main()
