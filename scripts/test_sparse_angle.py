import unittest
import numpy as np
from plane_kernel import Kernel, TC, serpentine, form_factors, local_mag
from sparse_angle import projected_sample, sources, two_outputs


class SparseAngleTest(unittest.TestCase):
    def test_all_projections(self):
        for coupling in (1 / 3, TC, 3 / 5):
            k = Kernel(coupling, 96)
            sites = [x for x in serpentine(1) if x != (0, 0)]
            coeff = sources(k, sites)
            bins = form_factors(k, 1)
            v = 1 / 3
            for t in (1.0, v, v / 3, np.linspace(0.12, 0.75, 8)):
                mass, mean, second, projection = two_outputs(coeff, v, t)
                np.testing.assert_allclose(mass, mean, atol=0, rtol=1e-12)
                np.testing.assert_allclose(second, projection, atol=0, rtol=1e-12)
                self.assertAlmostEqual(
                    mass[1] / mass[0], local_mag(bins, np.arctanh(v)), 11
                )

    def test_thin_support(self):
        k = Kernel(TC, 96)
        sites = [(1, 1), (4, 0), (-2, -3), (-2, 4)]
        for t in (0.1, 0.4):
            v = 0.31
            true, _, second, _ = two_outputs(sources(k, sites), v, t)
            mean = np.zeros(2)
            gram = np.zeros((2, 2))
            for i in range(16):
                kept = [x for j, x in enumerate(sites) if (i >> j) & 1]
                prob = t ** len(kept) * (1.0 - t) ** (4 - len(kept))
                y = projected_sample(k, 4, v, kept, t)
                mean += prob * y
                gram += prob * np.outer(y / true, y / true)
            np.testing.assert_allclose(true, mean, atol=0, rtol=1e-12)
            np.testing.assert_allclose(gram, second, atol=0, rtol=1e-12)


if __name__ == "__main__":
    unittest.main()
