"""Finite tests. Spectral tests use floating point, trace closures use integers."""

import unittest
from itertools import product
from fractions import Fraction as F
import numpy as np
from halfstep_ratios import finite


def sample(n, X=0.25, Y=0.25):
    w = np.array(list(product(range(2), repeat=n)))
    g = np.roll(w, -1, axis=1)
    S = g @ (1 << np.arange(n - 1, -1, -1))
    # U f(Sx)=f(x)
    U = np.eye(len(w))[:, S]
    a = w.sum(axis=1)
    d = lambda x: np.abs(x[:, None, :] - w[None, :, :]).sum(axis=2)
    L = X ** ((a[:, None] + a[None, :]) / 2) * Y ** ((d(w) + d(g)) / 2)
    return w, S, L, U


class Checks(unittest.TestCase):
    def test_shift_and_sign(self):
        for n in (3, 4, 5, 6):
            w, S, L, U = sample(n, 0.38, 0.53)
            np.testing.assert_allclose(L.T, L @ U, atol=1e-13)
            np.testing.assert_allclose(L @ L.T, L.T @ L, atol=1e-12)
            top = []
            for h in range(n):
                k = 2 * np.pi * h / n
                full = (
                    sum(
                        np.linalg.matrix_power(U, -j) * np.exp(1j * k * j)
                        for j in range(n)
                    )
                    / n
                )
                d, V = np.linalg.eigh(full)
                V = V[:, d > 0.5]
                M = np.exp(1j * k / 2) * (V.conj().T @ L @ V)
                np.testing.assert_allclose(M, M.conj().T, atol=2e-12)
                vals = np.linalg.eigvalsh(M)
                if h == 0:
                    vals = vals[:-1]
                top.extend((abs(v), h, v) for v in vals)
            peak, h, v = max(top)
            self.assertEqual(h, 0)
            self.assertGreater(v, 0)

    def test_torus_trace_direct(self):
        # X=Y=1/4, each half-step L entry is an integer after scaling by 2^(4n).
        # Enumerate minus sets on coordinates (t,a) with the seam (j-h,h).
        for n, j in [(3, 1), (3, 2), (4, 2), (3, 3)]:
            w, S, L, U = sample(n)
            M = np.rint((1 << (4 * n)) * L).astype(int).astype(object)
            Z = np.linalg.matrix_power(M, j)
            for h in range(n):
                seam = sum(
                    Z[i, b]
                    for i, b in enumerate(
                        np.linalg.matrix_power(U.astype(int), h).argmax(axis=0)
                    )
                )
                total = 0
                for bits in product((0, 1), repeat=n * j):

                    def get(t, a):
                        return bits[(t % j) * n + (a + (t // j) * h) % n]

                    disagreement = sum(
                        get(t, a) != get(t + 1, a + i)
                        for t in range(j)
                        for a in range(n)
                        for i in (0, -1)
                    )
                    total += 1 << (4 * n * j - 2 * sum(bits) - disagreement)
                self.assertEqual(seam, total)

    def test_plus_moments(self):
        X = 0.29
        for n in (4, 5, 6):
            _, _, L, _ = sample(n, X, 0.47)
            A = L @ L.T
            d, V = np.linalg.eigh(A)
            p = V[0, -1] ** 2
            r = d / d[-1]
            a = [np.linalg.matrix_power(L, 2 * j)[0, 0] for j in range(6)]
            for j in range(1, 5):
                t = sum(V[0, :-1] ** 2 * r[:-1] ** j) / p
                self.assertAlmostEqual(a[j] / (p * d[-1] ** j), 1 + t, places=11)
                self.assertLessEqual(t, (1 + 2 * X ** (2 * j + 1)) ** n - 1 + 1e-14)
                self.assertGreaterEqual(a[j + 1] * a[j - 1] / a[j] ** 2, 1 - 2e-14)

    def test_square_cells(self):
        def cell(x, y):
            i = (x + y - 1) // 2
            return i, i - y

        for x, y in product(range(-9, 10), repeat=2):
            i, j = cell(x, y)
            self.assertIn((x, y), [(i + j + a, i - j) for a in (1, 2)])
            for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)):
                c, d = cell(x + a, y + b)
                self.assertLessEqual(max(abs(i - c), abs(j - d)), 1)

    def test_ratio_table(self):
        targets = {
            1: (2142200217584, 2142200217585, 2371926968513, 2371926968514),
            3: (2155958268078, 2155958268079, 2371927041753, 2371927041754),
            5: (2155985957661, 2155985957663, 2371927041753, 2371927041754),
        }
        for m, r, b in finite(F(1, 4), F(1, 3)):
            if m in targets:
                a, c, p, q = targets[m]
                self.assertTrue(a <= 10**14 * r.l <= 10**14 * r.h <= c)
                self.assertTrue(p <= 10**14 * b.l <= 10**14 * b.h <= q)


if __name__ == "__main__":
    unittest.main()
