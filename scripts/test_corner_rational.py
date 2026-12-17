"""Exact orthogonal compression checks."""

import unittest
from fractions import Fraction as F
import numpy as np
import corner_rational as cr
from corner_perron import certificate
from test_rows import dense


class ExactTests(unittest.TestCase):
    def setUp(self):
        self.q = F(3, 5)
        self.r = F(4, 5)

    def test_orthogonal(self):
        for A in [
            np.array([[2, 0, 1], [1, -2, 1], [1, 1, 3], [2, -1, 0]], dtype=object),
            np.array([[1, 1], [1, -1], [1, 0], [0, 1]], dtype=object),
            np.array([[1, -1, 1], [1, -1, 1], [1, -1, 1]], dtype=object),
        ]:
            G = (A @ A.T) * F(1, sum(x * x for x in A.flat))
            t = F(1, 10**5)
            Q, n = cr.jacobi(G, 2, t)
            self.assertTrue((Q.T @ Q == cr.eye(2)).all())
            loss = 1 - np.trace(Q.T @ G @ Q)
            optimum = np.linalg.eigvalsh(np.array(G, dtype=float))[:-2].sum()
            self.assertLessEqual(float(loss), optimum + float(t) + 1e-13)
            self.assertGreater(n, 0)

    def test_exact_sweep(self):
        x = F(1, 3)
        T = dense(4, self.q, self.r, x)
        A = cr.transfer(cr.plus(4), self.q, self.r, x)
        B, loss, n = cr.compress(A, 2, F(1, 1000))
        self.assertGreater(n, 0)
        self.assertEqual(cr.dot(A, A), sum(z * z for z in T[:, 0]))
        self.assertEqual(cr.dot(B, B), cr.dot(A, B))
        self.assertEqual(cr.dot(B, B), cr.dot(A, A) * (1 - loss))
        # One exact row has MPS bond two.
        self.assertLessEqual(loss, F(3, 1000))

    def test_schedules(self):
        x = F(1, 4)
        for p in (3, 15, 64):
            L, D, t, N, b = cr.params(self.q, self.r, x, p)
            eps = F(1, 1 << p)
            self.assertTrue(L % 2 == 1 and D > 0 and D & (D - 1) == 0)
            self.assertLessEqual(t * L, (eps * self.r / 256) ** 2)
            self.assertLessEqual(32 * (1 + 2 * L) * x**b, 1)
            self.assertLessEqual(F(1, 2 * 4**N), eps * self.r / 64)

    def test_direct_solve(self):
        for x, k in ((F(1, 10**5), 8), (F(1, 10**9), 20)):
            a, b = cr.solve(self.q, self.r, x, k)
            p, m, *_ = certificate(5, self.q, self.r, x, 3, 3, 4, 200)
            for (lo, hi), z in zip([a, b], [p, m]):
                self.assertLess(lo, z.l)
                self.assertGreater(hi, z.h)
                self.assertLessEqual(hi - lo, F(2, 1 << k))


if __name__ == "__main__":
    unittest.main()
