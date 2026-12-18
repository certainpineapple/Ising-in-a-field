"""Two exact obstructions to uniform one-sided bounds. Python >=3.10."""

from fractions import Fraction as F
from functools import lru_cache
import unittest


@lru_cache(None)
def traces(w, n):
    """Trace of B^n and B^(2n), B a dense integer row matrix.
    Spins use 1 for minus. No symmetry reduction or numerical eigenvalues.
    """
    states = range(1 << w)

    def walls(t):
        rot = (t >> 1) | ((t & 1) << (w - 1))
        return (t ^ rot).bit_count()

    def weight(s, t):
        k = t.bit_count()
        return (31**k) << (7 * w - walls(t) - (s ^ t).bit_count() - 5 * k)

    rows = [[weight(s, t) for t in states] for s in states]

    def square(a):
        cols = list(zip(*a))
        return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]

    if n < 1 or n & (n - 1):
        raise ValueError("n must be a power of 2")
    while n > 1:
        rows = square(rows)
        n //= 2
    return (
        sum(rows[s][s] for s in states),
        sum(rows[s][t] * rows[t][s] for s in states for t in states),
    )


def mixed_ratio():
    a, b = traces(3, 8)
    c, d = traces(6, 8)
    return F(a**4 * d, b**2 * c**2)


class CoverSigns(unittest.TestCase):
    def test_rectangular_mixed(self):
        ratio = mixed_ratio()
        self.assertLess(F(9973662044, 10**10), ratio)
        self.assertLess(ratio, F(9973662045, 10**10))

    def test_independent_recursion(self):
        from projection_bounds import orbits, row_transfer

        for w in (3, 6):
            step, _, denom = row_transfer(w, F(1, 2), F(31, 32))
            self.assertEqual(denom, 128**w)
            a = b = 0
            for s, mult in orbits(w):
                v = [int(i == s) for i in range(1 << w)]
                for j in range(16):
                    v = step(v)
                    if j == 7:
                        a += mult * v[s]
                b += mult * v[s]
            self.assertEqual((a, b), traces(w, 8))

    def test_square_sign(self):
        self.assertGreater(F(15, 8) ** 3, 4 * F(8, 5))
        for m in (3, 4, 8, 16):
            N = m * m
            q = F(1, 16 * N)
            X = 1 - q
            self.assertGreater((1 + X ** (2 * N)) ** 3, 4 * (1 + q) ** (6 * N - 2))


if __name__ == "__main__":
    unittest.main()
