"""Dense reference checks for small corner and row tensors."""

from fractions import Fraction as F
from itertools import product
import unittest
import numpy as np
import corner_exterior as ce
import corner_cones as co
import corner_doubling as cd
import corner_perron as cp


def dense(L, q, r, X, periodic=False):
    V = np.array([[1, q], [0, r]], dtype=object)
    W = co.kron([V] * L)
    d = []
    for t in range(1 << L):
        row = [(t >> j) & 1 for j in range(L)]
        n = sum(a ^ b for a, b in zip(row, row[1:]))
        n += (row[0] ^ row[-1]) if periodic else row[0] + row[-1]
        d.append(q**n * X ** t.bit_count())
    return (W * np.array(d, dtype=object)) @ W.T


def explicit(A):
    N = 1 << len(A)
    v = np.empty((N, N), dtype=object)
    for i, j in product(range(N), repeat=2):
        M = np.array([[1]], dtype=object)
        for k, (a, d) in enumerate(A):
            M = (M @ a[:, i >> k & 1, j >> k & 1, :]) * F(1, d)
        v[i, j] = M[0, 0]
    return v


class RowTests(unittest.TestCase):
    def setUp(self):
        self.q = F(3, 5)
        self.r = F(4, 5)
        self.X = F(1, 4)

    def test_corner(self):
        for n in range(1, 5):
            self.assertGreater(co.check(n), 0)
            self.assertEqual(ce.pivot_check(n), 1 << n)
            self.assertGreater(ce.cuts_check(n), 0)

    def test_rows(self):
        q, r, X = self.q, self.r, self.X
        for L in (1, 2, 3, 4):
            Y = dense(L, q, r, X)
            T = cd.row(L, q, r, X)
            self.assertTrue((Y == explicit(T)).all())
            self.assertTrue((Y @ Y == explicit(cd.square(T))).all())
            for n in (2, 3, 4, 5):
                tr = np.trace(np.linalg.matrix_power(Y, n))
                self.assertEqual(tr, cp.short_trace(L, n, q, X))
            inn = cd.inner(T, T, 80)
            self.assertLessEqual(inn.l, np.trace(Y @ Y))
            self.assertGreaterEqual(inn.h, np.trace(Y @ Y))

    def test_doubling(self):
        for L in (2, 4):
            for q, r, X in [(self.q, self.r, self.X), (F(5, 13), F(12, 13), F(9, 10))]:
                Y = dense(L, q, r, X)
                O = np.array([[1, -2 * q / r], [0, -1]], dtype=object)
                H = co.kron(
                    [
                        O if i == (L - 1) // 2 else np.eye(2, dtype=object)
                        for i in range(L)
                    ]
                )
                Z, M, _ = cd.cylinder(L, q, r, X, 3, 2, bits=210, prec=28)
                P = np.linalg.matrix_power(Y, 8)
                tr = np.trace(P)
                mt = np.trace(H @ P) / tr
                self.assertLessEqual(Z.l, tr)
                self.assertGreaterEqual(Z.h, tr)
                self.assertLessEqual(M.l, mt)
                self.assertGreaterEqual(M.h, mt)

    def test_perron(self):
        q, r, X = self.q, self.r, F(9, 10)
        L = 5
        Y = np.asarray(dense(L, q, r, X), dtype=float)
        eig, vec = np.linalg.eigh(Y)
        z, m, _, _ = cp.strip(L, q, r, X, 1, 25, 6, 210)
        O = np.array([[1.0, -2 * float(q / r)], [0.0, -1.0]])
        S = np.asarray(
            co.kron([O if i == 2 else np.eye(2) for i in range(L)]), dtype=float
        )
        mg = vec[:, -1] @ S @ vec[:, -1]
        self.assertLessEqual(float(z.l), eig[-1])
        self.assertGreaterEqual(float(z.h), eig[-1])
        self.assertLessEqual(float(m.l), mg)
        self.assertGreaterEqual(float(m.h), mg)

    def test_bad_vector_rejected(self):
        T = cd.row(4, self.q, self.r, self.X)
        U = np.array([0, 1], dtype=object).reshape(1, 2, 1, 1)
        with self.assertRaises(ArithmeticError):
            cp.check(T, [(U, 1)] * 4, self.q, self.r, self.X, 4, 200)


if __name__ == "__main__":
    unittest.main()
