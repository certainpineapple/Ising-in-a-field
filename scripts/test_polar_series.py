import math
import unittest
from fractions import Fraction as F
import numpy as np
import mpmath as mp

from polar_series import parameters, modes, coefficients, winding, evaluate
from cylinder_check import spectrum
from rational_functions import rational_root


def torus(w, h, q, c):
    """Independent spin enumeration. Trace out each midpoint at once."""
    n = w * h
    Z, M = np.zeros(n + 1), np.zeros(n + 1)
    for state in range(1 << n):
        bits = [(state >> i) & 1 for i in range(n)]
        p = np.array([1.0])
        for i, x in enumerate(bits):
            right = w * (i // w) + (i + 1) % w
            up = (i + w) % n
            b = x + bits[up]
            p = np.convolve(p, [c**b, c ** (2 - b)]) * q ** (x != bits[right])
        Z += p
        M += p * (1 - 2 * sum(bits) / n)
    return Z, M


class PolarTest(unittest.TestCase):
    def test_moving_field(self):
        for K, H in ((0.3, 0.7), (0.08, 0.1), (0.44, 0.0002), (1.8, 0.6)):
            q, c, u = parameters(K, H)
            self.assertTrue(0 < u < math.exp(-2 * H))
            v = math.exp(-H)
            G = np.array([[1 + c * c * u, c * (1 + u)], [c * (1 + u), c * c + u]])
            np.testing.assert_allclose(
                G / G[0, 0], [[1, q * v], [q * v, v * v]], rtol=2e-14
            )

    def test_midpoint_polynomial(self):
        K, H = 0.31, 0.41
        q, c, u = parameters(K, H)
        Z, M = torus(3, 3, q, c)
        np.testing.assert_allclose(abs(np.roots(Z)), 1, rtol=1e-10)
        for t in (0.1 + 0.7j, -0.6 + 0.7j, 0.99j, 0.95, -0.999):
            self.assertGreater(
                (np.polyval(M[::-1], t) / np.polyval(Z[::-1], t)).real, 0
            )
        configs = 1 - 2 * ((np.arange(512)[:, None] >> np.arange(9)) & 1)
        s = configs.reshape((-1, 3, 3))
        e = sum((s * np.roll(s, 1, axis=ax)).sum(axis=(1, 2)) for ax in (1, 2))
        logw = K * (e - 18) + H * (configs.sum(axis=1) - 9)
        z = np.polyval(Z[::-1], u) / (1 + c * c * u) ** 9
        self.assertAlmostEqual(z, np.exp(logw).sum(), 12)
        self.assertAlmostEqual(
            np.polyval(M[::-1], u) / np.polyval(Z[::-1], u),
            np.exp(logw) @ configs.mean(axis=1) / z,
            12,
        )

    def test_exact_winding(self):
        q, c = F(32, 45), F(1, 3)
        self.assertEqual(modes(q, c, rational_root), (F(143, 135), F(7, 143), F(1, 4)))
        for m in range(3, 7):
            _, p, M = coefficients(q, c, m, m, rational_root)
            _, p2, M2 = coefficients(q, c, m, m + 1, rational_root)
            self.assertTrue(all(isinstance(x, F) for x in p + M))
            self.assertEqual(p[1], F(625, 2601))
            self.assertEqual(M[0], F(15, 17))
            self.assertEqual(p[:m], p2[:m])
            self.assertEqual(M[:m], M2[:m])
            self.assertEqual(p[m] - p2[m], winding(q, c, m, rational_root))

    def test_series_and_transfer(self):
        K, H = 0.27, 0.91
        q, c, u = parameters(K, H)
        for m in (3, 5):
            p, M, _ = spectrum(m, K, H)
            n = 13
            lam, A, B = coefficients(q, c, n, m)
            approx = (
                2 * K
                + H
                + math.log(lam)
                - math.log1p(c * c * u)
                + np.polyval(A[::-1], u)
            )
            tail = u ** (n + 1) / (1 - u)
            self.assertLess(abs(approx - p), tail / (n + 1) + 2e-14)
            self.assertLess(abs(np.polyval(B[::-1], u) - M), 2 * B[0] * tail + 2e-14)

    def test_plane_enclosure(self):
        with mp.workdps(36):
            K = mp.log(2) / 2
            p, M, dp, dM = evaluate(K, -K, 6, mp)
            self.assertLess(p - dp, mp.mpf("1.0783391221818286"))
            self.assertGreater(p + dp, mp.mpf("1.0783391222198928"))
            self.assertLess(-M - dM, mp.mpf(".90174927410526374"))
            self.assertGreater(-M + dM, mp.mpf(".90174931067813869"))


if __name__ == "__main__":
    unittest.main()
