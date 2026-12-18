"""Finite checks of the angular recursion, padding and moment identities."""

import unittest
from itertools import product
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from corner_series import reference
from corner_scalar import Angular
from test_corner_fixed import step, corner, halfrow


def finite_value(L, A, w, q, r):
    z = L
    for b in w:
        z = z @ (A[0] + (r / q) * A[1] if b else A[0])
    return np.trace(z)


class LocalChecks(unittest.TestCase):
    def test_sector_recursion(self):
        q, r, x = F(3, 5), F(4, 5), F(7, 15)
        V = np.array([[1, 0], [q, r]], dtype=object)
        for n in (1, 2):
            L, A = corner(n, q, r, x), halfrow(n, q, r, x)
            K, B = corner(n + 1, q, r, x), halfrow(n + 1, q, r, x)
            np.testing.assert_array_equal(step(A, q, r, x), B)
            C = sum(
                x**s
                * np.kron(
                    np.outer(v, v),
                    (v[0] * A[0] + v[1] * A[1]) @ L @ (v[0] * A[0] + v[1] * A[1]),
                )
                for s, v in enumerate(V)
            )
            np.testing.assert_array_equal(C, K)
            for t in range(4):
                for w in product((0, 1), repeat=t):
                    y = 0
                    for s in product((0, 1), repeat=t + 1):
                        turns = sum(i != j for i, j in zip(s, s[1:] + s[:1]))
                        m = (
                            2 * sum(s)
                            + turns
                            - 2 * sum(a * b for a, b in zip(w, s[1:]))
                        )
                        y += x ** sum(s) * q**m * finite_value(L, A, s + s[:1], q, r)
                    self.assertEqual(y, finite_value(K, B, w, q, r))

    def test_scalar(self):
        q = F(3, 5)
        alg = Angular(q * q)
        self.assertEqual(alg.solve(5), reference(q, 5))
        # Both zero-padding limits for two marked letters.
        for i in range(1, 5):
            for n in (i + 1, i + 2):
                self.assertEqual(
                    alg.ratio(i, 2 * i + 2, 3 << i), alg.ratio(i, 2 * n + 2, 3 << n)
                )
                self.assertEqual(
                    alg.ratio(i, i + 2, 1 + (2 << i)), alg.ratio(i, n + 2, 1 + (2 << n))
                )

    def test_literal(self):
        # Direct binary enumeration and ordinary division of power series.
        Y = F(9, 25)
        alg = Angular(Y)

        @lru_cache(None)
        def raw(n, w):
            if n == 0:
                return F(1)
            total = F(0)
            for s in product((0, 1), repeat=len(w) + 1):
                k = sum(s)
                if k == 0 or k > n:
                    continue
                ring = s + s[:1]
                b = sum(u != v for u, v in zip(ring, ring[1:])) // 2
                total += Y ** (k + b - sum(u * v for u, v in zip(w, s[1:]))) * g(
                    n - k, ring
                )
            return total

        @lru_cache(None)
        def g(n, w):
            return raw(n, w) - sum(
                raw(i, (0,) * len(w)) * g(n - i, w) for i in range(1, n + 1)
            )

        for n in range(4):
            for t in range(4):
                for w in product((0, 1), repeat=t):
                    self.assertEqual(g(n, w), alg.coefficient(n, "".join(map(str, w))))

    def test_gram(self):
        alg = Angular(F(9, 25))
        for n in range(4):
            for w, v in (("", "1"), ("10", "011"), ("01", "0"), ("", "")):
                k, h = alg.kernels(n, w, v)
                self.assertEqual((k, h), alg.kernels(n, v, w))
                for more in (1, 2):
                    z = "0" * (n + more)
                    self.assertEqual(k, alg.coefficient(n, z + w[::-1] + v + z))
                    self.assertEqual(h, alg.coefficient(n, v + z + w[::-1]))
                for b in "01":
                    self.assertEqual(
                        alg.kernels(n, b + w, v)[0], alg.kernels(n, w, b + v)[0]
                    )

    def test_moment_error(self):
        # A synthetic spectral measure tests the algebra only.
        mu = ((F(1), F(1, 2)), (F(2, 5), F(1, 3)), (F(1, 7), F(1, 6)))
        m = [sum(p * u**n for u, p in mu) for n in range(18)]
        for t in range(15):
            d = m[t] * m[t + 3] - m[t + 1] * m[t + 2]
            self.assertGreater(d, 0)
            self.assertEqual(
                d,
                sum(
                    p * q * (u * v) ** t * (u - v) ** 2 * (u + v)
                    for u, p in mu
                    for v, q in mu
                )
                / 2,
            )

    def test_modular(self):
        Y = F(25, 169)
        exact = Angular(Y)
        field = Angular(Y, 1000003)
        self.assertEqual(field.solve(6), [field.cast(z) for z in exact.solve(6)])
        with self.assertRaises(ValueError):
            Angular(Y, 15)
        with self.assertRaises(ValueError):
            Angular(Y, 13)
        with self.assertRaises(ValueError):
            Angular(Y, 5)
        with self.assertRaises(ValueError):
            field.coefficient(1, "02")


if __name__ == "__main__":
    unittest.main()
