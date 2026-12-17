"""Finite identities around the formal recursion and the compact equations.
Analytic uniqueness and dense range are not inferred from these tests.
"""

from fractions import Fraction as F
from itertools import product
import unittest
import numpy as np
from corner_series import Series, reference
from corner_leading import first_missed, scalar
from corner_exterior import edge, make
from test_corner_equivalence import row, columns, pair


def step(A, q, r, x):
    v = np.array([[1, 0], [q, r]], dtype=object)
    return np.array(
        [
            sum(
                x**s
                * v[s, i]
                * np.kron(np.outer(v[s], v[s]), v[s, 0] * A[0] + v[s, 1] * A[1])
                for s in (0, 1)
            )
            for i in (0, 1)
        ]
    )


def psi(A, u, L):
    return np.array(
        [
            u @ np.linalg.multi_dot([A[i] for i in w]) @ u
            for w in product([0, 1], repeat=L)
        ]
    )


def zbox(l, n, q, r, x):
    T = row(l, q, r, x)
    y = T[:, 0]
    for _ in range(n - 1):
        y = T @ y
    return y[0]


def reverse(n):
    return [int(format(i, "0%db" % n)[::-1], 2) for i in range(1 << n)]


def halfrow(n, q, r, x):
    v = [np.array([F(1), F(0)], dtype=object), np.array([q, r], dtype=object)]
    a = np.zeros((2, 1 << n, 1 << n), dtype=object)
    for word in product(range(2), repeat=n):
        M = np.ones((1, 1), dtype=object)
        for s in word:
            M = np.kron(M, np.outer(v[s], v[s]))
        c = x ** sum(word) * q ** (
            sum(t != u for t, u in zip(word[1:], word)) + word[-1]
        )
        for i in range(2):
            a[i] += c * v[word[0]][i] * M
    return a


def corner(n, q, r, x):
    a = np.array(edge(make(n, q, x), q, r), dtype=object)
    pi = reverse(n)
    return a[np.ix_(pi, pi)]


def scalar_fake(q=0.6, r=0.8, x=0.9):
    # One-dimensional stationary point. It meets all the cubic equations
    # but its two-component column has non-dense range.
    t = 0.0
    for _ in range(120):
        t = x * (q + r * t) ** 3 * (r - q * t)
    a = 1 / np.sqrt(1 + t * t)
    b = t * a
    c = q * a + r * b
    z = a**4 + x * c**4
    err = max(
        abs(1 - a * a - b * b),
        abs(z * a - a**3 - x * q * c**3),
        abs(z * b - x * r * c**3),
    )
    return -np.log(q) - 0.5 * np.log(x) + np.log(z), err


def square_cubic(m, q=0.6, r=0.8, x=0.9):
    # Evaluate the finite square analogue with left and right reflection.
    L = corner(m, F(3, 5), F(4, 5), F(9, 10)).astype(float)
    assert (q, r, x) == (0.6, 0.8, 0.9)
    C = columns(q, r, x, m)
    D = L / (np.linalg.norm(L @ L) ** 0.5)
    t, V = np.linalg.eigh(D)
    root = (V * np.sqrt(t.clip(min=0))) @ V.T
    norm = np.linalg.norm([D @ ci @ D for ci in C])
    B, E = [root @ ci @ root / norm for ci in C]
    W = q * B + r * E
    z0 = np.linalg.norm(B @ B) ** 2
    z1 = x * np.linalg.norm(W @ W) ** 2
    z = z0 + z1
    res = [
        D @ D @ D - B @ D @ B - E @ D @ E,
        z * D @ B @ D - B @ B @ B - q * x * W @ W @ W,
        z * D @ E @ D - r * x * W @ W @ W,
    ]
    return (
        -np.log(q) - 0.5 * np.log(x) + np.log(z),
        (z0 - z1) / z,
        max(np.linalg.norm(a) for a in res),
    )


class FixedCheck(unittest.TestCase):
    def test_mixed_end(self):
        q, r, x = F(3, 5), F(4, 5), F(5, 8)
        b = np.array([[[2, -1], [-1, 1]], [[3, 2], [2, 2]]], object)
        u = np.array([1, F(-1, 3)], object)
        a = np.array([[[3, 1], [1, 1]], [[1, -1], [-1, 4]]], object)
        t = np.array([F(5, 4), -1], object)
        for L in (2, 3, 4):
            T = row(L, q, r, x, True)
            C = a
            for j in range(1, 4):
                C = step(C, q, r, x)
                G = np.linalg.matrix_power(pair(C, b), L)
                Z = np.kron(np.eye(2**j, dtype=int), np.kron(t, u))
                left = psi(a, t, L) @ np.linalg.matrix_power(T, j) @ psi(b, u, L)
                self.assertEqual(left, np.trace(Z @ G @ Z.T))

    def test_rotation_exact(self):
        q, r, x = F(3, 5), F(4, 5), F(7, 13)
        for m in (1, 2, 3):
            L = corner(m, q, r, x)
            C = halfrow(m, q, r, x)
            for c in (0, 1):
                T = row(2 * m + c, q, r, x)
                y = T[:, 0]
                for _ in range(m - 1):
                    y = T @ y
                z = y.reshape(1 << m, 1 << c, 1 << m)[reverse(m)]
                if c == 0:
                    np.testing.assert_array_equal(z[:, 0, :], L @ L)
                else:
                    for i in range(2):
                        np.testing.assert_array_equal(z[:, i, :], L @ C[i] @ L)

    def test_central_traces(self):
        q, r, x = F(3, 5), F(4, 5), F(9, 10)
        for m in (1, 2):
            L = corner(m, q, r, x)
            A, B = halfrow(m, q, r, x)
            rect = zbox(2 * m, 2 * m + 1, q, r, x)
            sq = zbox(2 * m, 2 * m, q, r, x)
            big = zbox(2 * m + 1, 2 * m + 1, q, r, x)
            self.assertEqual(np.trace(np.linalg.matrix_power(L, 4)), sq)
            self.assertEqual(sum(np.sum((L @ Y @ L) ** 2) for Y in (A, B)), rect)
            z0 = np.trace(np.linalg.matrix_power(L @ A, 4))
            z1 = x * np.trace(np.linalg.matrix_power(L @ (q * A + r * B), 4))
            self.assertEqual(z0 + z1, big)
            p, M, _ = square_cubic(m)
            self.assertAlmostEqual(
                p, np.log(float(big * sq / (rect * rect * q))) - 0.5 * np.log(0.9)
            )
            self.assertAlmostEqual(M, float((z0 - z1) / big))

    def test_false_branch(self):
        p, err = scalar_fake()
        self.assertLess(err, 1e-13)
        self.assertLess(p, 0.765)
        self.assertGreater(0.7682765578143994 - p, 0.003)

    def test_formal_singular(self):
        for q, r in [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))]:
            # scalar returns log growth, reference stores j times its jth coefficient.
            ref = [x / max(j, 1) for j, x in enumerate(reference(q, 5))]
            sc = scalar(q, r)
            self.assertEqual(sc[:4], ref[:4])
            self.assertEqual(ref[4] - sc[4], first_missed(1, q)[1])
            for t in [2, 6]:
                res, hist = Series(q, t, leading=True).solve()
                target = reference(q, 2 * t)
                self.assertEqual(res[:-1], target[:-1])
                k, c, _ = first_missed(len(hist[-1]), q)
                self.assertEqual(target[-1] - res[-1], k * c)

    def test_formal_multiple(self):
        q = F(3, 5)
        engine = Series(q, 16, 1000003, True)
        res, hist = engine.solve()
        self.assertEqual(hist[-1], (0, 2, 6, 8, 10, 12, 14))
        z = reference(q, 32)
        self.assertEqual(res[:-1], [engine.cast(s) for s in z[:-1]])
        k, c, items = first_missed(len(hist[-1]), q)
        self.assertEqual((k, len(items)), (32, 2))
        self.assertEqual(engine.red(engine.cast(z[-1]) - res[-1]), engine.cast(k * c))


if __name__ == "__main__":
    for n in range(1, 4):
        print("square", n, square_cubic(n), flush=True)
    print("scalar false branch", scalar_fake(), flush=True)
    unittest.main()
