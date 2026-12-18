import unittest
import math
import numpy as np
from cylinder_check import spectrum
from sign_projection import (
    skew_kernel,
    skew_field,
    pfaffian,
    sample_all,
    Kernel,
    serpentine,
    form_factors,
)


class WindingTest(unittest.TestCase):
    def test_spectrum(self):
        n = 6
        K, H = 0.37, 0.14
        spins = 1.0 - 2.0 * ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)
        w = K * np.sum(spins * np.roll(spins, 1, axis=1), axis=1) + H * spins.sum(
            axis=1
        )
        t = np.exp(0.5 * (w[:, None] + w) + K * spins @ spins.T)
        eig, vec = np.linalg.eigh(t)
        exact = [
            np.log(eig[-1]) / n,
            vec[:, -1] ** 2 @ spins.mean(axis=1),
            np.log(eig[-1] / eig[-2]),
        ]
        np.testing.assert_allclose(spectrum(n, K, H), exact, rtol=0, atol=1e-11)

    def test_empty(self):
        a = skew_kernel(Kernel(0.38, 32), [])
        for scaled in (True, False):
            np.testing.assert_array_equal(
                sample_all(a, skew_field(0, 0.37, scaled)), [1]
            )

    def test_signs(self):
        kernel = Kernel(0.38, 64)
        pts = serpentine(1)
        edges = list(zip(pts, pts[1:]))
        a = skew_kernel(kernel, edges)
        for i in range(256):
            sub = [e for j, e in enumerate(edges) if (i >> j) & 1]
            ids = [j for j in range(16) if (i >> (j // 2)) & 1]
            self.assertAlmostEqual(pfaffian(a[np.ix_(ids, ids)]), kernel.corr(sub), 11)
        u = math.tanh(0.23)
        z = np.polynomial.polynomial.polyval(u, form_factors(kernel, 1).sum(axis=1))
        for scaled in (True, False):
            b = skew_field(8, u, scaled)
            if scaled:
                self.assertLess(np.linalg.norm(b, 2), 1 + 1e-12)
            self.assertAlmostEqual(sample_all(a, b).mean(), z, 11)


if __name__ == "__main__":
    unittest.main()
