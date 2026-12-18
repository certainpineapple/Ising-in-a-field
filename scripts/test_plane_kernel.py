import itertools
import math
import unittest
from fractions import Fraction as F

import numpy as np

from plane_kernel import (
    Kernel,
    TC,
    form_factors,
    local_mag,
    positive_root,
    run_kernel,
    serpentine,
    signs_grid,
)
from screening import zero_histogram, mag_direct


class PlaneKernelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.params = ((1 / 3, F(1, 2)), (TC, None), (3 / 5, F(1, 4)))
        cls.kernels = {t: Kernel(t, 96) for t, _ in cls.params}

    def test_bulk_symbol(self):
        p = np.array([0.1, 0.56, 2.67, 4.33, 5.01])
        for t, _ in self.params:
            z = np.linalg.det(signs_grid(t, p))
            target = (1 - 2 * t - t * t) ** 2 + 2 * t * (1 - t * t) * (
                2 - np.cos(p)[:, None] - np.cos(p)
            )
            np.testing.assert_allclose(z, target, rtol=0, atol=1e-14)

    def test_paths_and_cycle(self):
        a, b, c, d = (0, 0), (1, 0), (1, 1), (0, 1)
        for t, _ in self.params:
            k = self.kernels[t]
            self.assertAlmostEqual(
                k.corr([(a, b), (b, c), (c, d), (d, a)]), 1.0, places=12
            )
            self.assertAlmostEqual(
                k.corr([(a, b)]), k.corr([(d, a), (d, c), (c, b)]), places=12
            )
            self.assertAlmostEqual(
                k.corr([(a, b), (d, c)]), k.corr([(a, d), (b, c)]), places=12
            )
            self.assertAlmostEqual(
                k.corr([(a, b), (b, c)]), k.corr([(a, d), (d, c)]), places=12
            )
            self.assertAlmostEqual(
                k.corr([(a, b), (d, c)]),
                2 * k.corr([(a, b)]) ** 2 - k.corr([(a, b), (b, c)]) ** 2,
                places=12,
            )
        k = self.kernels[TC]
        self.assertAlmostEqual(k.corr([(a, b)]), math.sqrt(0.5), places=12)
        self.assertLess(abs(k.corr([(a, b), (b, c)]) - 2 / math.pi), 4e-8)

    def test_path_sum(self):
        # Work directly with all 256 path subsets, independently of source enumeration.
        u = 1 / 3
        pts = serpentine(1)
        edges = list(zip(pts, pts[1:]))
        b = run_kernel(8, u)
        for t, q in self.params:
            if q is None:
                continue
            k = self.kernels[t]
            mat = k.matrix(edges)
            z = y = 0.0
            for p in itertools.product((0, 1), repeat=8):
                pp = (0,) + p + (0,)
                s = {i for i in range(9) if pp[i] != pp[i + 1]}
                sel = [i for i, x in enumerate(p) if x]
                rows = [2 * i + j for i in sel for j in (0, 1)]
                corr = positive_root(mat[np.ix_(rows, rows)])
                w = np.linalg.det(b[np.ix_(sel, sel)])
                self.assertAlmostEqual(w, u ** len(s), places=14)
                z += corr * w
                y += corr * u ** len(s ^ {4})
            m = local_mag(form_factors(k, 1), math.atanh(u))
            self.assertAlmostEqual(y / z, m, places=13)
            self.assertLess(float(mag_direct(zero_histogram(1, q), F(1, 2))), m)
            self.assertGreater(
                float(mag_direct(zero_histogram(1, q, True), F(1, 2))), m
            )
            self.assertAlmostEqual(local_mag(form_factors(k, 0), math.atanh(u)), u)


if __name__ == "__main__":
    unittest.main()
