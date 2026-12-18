"""Finite checks for the transfer-window, momentum and cylinder formulas."""

import unittest
from math import gcd, factorial
from fractions import Fraction as F
from itertools import product
import numpy as np

from helical_grade import check
from helical_bounds import det_estimate, plane_tail


def transfers(n, K, H):
    x = np.array(list(product((-1, 1), repeat=n)), dtype=float)
    s = x.sum(axis=1)
    adj = np.roll(x, -1, axis=1)
    d = K * (x * adj).sum(axis=1) + H * s
    T = np.exp((d[:, None] + d[None, :]) / 2 + K * (x @ x.T))
    L = np.exp((H / 2) * (s[:, None] + s[None, :]) + K * ((x + adj) @ x.T))
    return T, L @ L.T


class WindowTests(unittest.TestCase):
    def test_middle_row(self):
        for n in (3, 4, 5, 6):
            for T in transfers(n, 0.29, 0.12):
                d, V = np.linalg.eigh(T)
                v = abs(V[:, -1])
                for ell in (1, 2, 4):
                    P = np.linalg.matrix_power(T / d[-1], ell)
                    diag = np.diag(P @ P)
                    Q = P**2 / diag[:, None]
                    np.testing.assert_allclose(Q.sum(1), 1, atol=1e-13)
                    np.testing.assert_allclose(
                        np.sqrt(Q) @ v, v / np.sqrt(diag), rtol=2e-12
                    )
                    np.testing.assert_allclose(
                        (V / v[:, None]) ** 2 @ ((d / d[-1]) ** (2 * ell)),
                        diag / v**2,
                        rtol=3e-12,
                    )
                    R = np.sqrt(Q)
                    np.testing.assert_allclose(
                        R @ R.T, (P @ P) / np.sqrt(np.outer(diag, diag)), atol=2e-12
                    )

    def test_reduced_winding_fourier(self):
        # Finite support, complex asymmetric input to distinguish both signs.
        t = np.arange(-21, 22)
        A = 1 / (2 + t * t) + 1j * t / (1 + t * t)
        for n in range(3, 14):
            for j in range(1, 9):
                eta = []
                for s in range(n):
                    eta.append(
                        sum(
                            v
                            for r, v in zip(t, A)
                            if (j * s - r) % n == 0 and gcd((j * s - r) // n, j) == 1
                        )
                        / j
                    )
                expected = np.fft.fft(eta)
                for h in range(n):
                    b = np.arange(j)
                    u = np.array([a for a in range(j) if gcd(a, j) == 1])
                    c = np.exp(-2j * np.pi * np.outer(h + n * b, u) / j).sum(1)
                    f = np.exp(-2j * np.pi * np.outer((h / n + b) / j, t)) @ A
                    self.assertLess(abs(expected[h] - (c @ f) / (j * j)), 1e-12)

    def test_omitted_short_lengths_and_repeated_roots(self):
        # Series for D from moments l>=3 versus product with a repeated zero.
        roots = [F(1, 3), F(1, 3), F(1, 8)]
        N = 16
        S = [sum(x**j for x in roots) for j in range(N + 1)]
        g = [F(1)]
        for m in range(1, N + 1):
            g.append(-sum((S[j] * g[m - j] for j in range(3, m + 1)), F()) / m)
        q = [
            sum(
                S[1] ** (m - 2 * k)
                * (S[2] / 2) ** k
                / (factorial(m - 2 * k) * factorial(k))
                for k in range(m // 2 + 1)
            )
            for m in range(N + 1)
        ]
        for x in roots:
            for i in range(N, 0, -1):
                q[i] -= x * q[i - 1]
        self.assertEqual(q, g)

    def test_activity_signs(self):
        for m in range(2, 9):
            self.assertLess(check(m, F(1, 4)), 0)
            self.assertEqual(check(m, F(2 * m - 2, 2 * m - 1)), 0)
            self.assertGreater(check(m, F(99, 100)), 0)
        self.assertEqual(check(4, F(1, 4)), F(-185895, 4294967296))

    def test_direct_intervals(self):
        Y, X = F(1, 4), F(1, 100)
        result = det_estimate(5, Y, X)
        p, M = plane_tail(5, Y, X, result, F(1, 3))
        for a, b, iv in [
            ("2.9963594323985766", "2.9963594323987285", p),
            ("0.9987413436607450", "0.9987413436637917", M),
        ]:
            self.assertTrue(F(a) <= iv.l <= iv.h <= F(b))
        self.assertEqual(result["count"], 20)

    def test_denominator_and_radius_guards(self):
        Y = X = F(1, 4)
        a = det_estimate(3, Y, X)
        self.assertGreater(a["B"].l, 0)
        with self.assertRaises(ValueError):
            plane_tail(3, Y, X, a, X)
        p, M = plane_tail(3, Y, X, a, F(1, 2))
        self.assertGreater(p.h - p.l, 10**5)
        a["B"] = type(p)(-1, 1)
        with self.assertRaises(ArithmeticError):
            plane_tail(3, Y, X, a, F(1, 2))


if __name__ == "__main__":
    unittest.main()
