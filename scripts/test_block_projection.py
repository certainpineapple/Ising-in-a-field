from itertools import combinations
import unittest
import numpy as np
import mpmath as mp

from shared_sign_codes import graph_sources
from block_projection import local_gain, critical_gain


class ProjectionTest(unittest.TestCase):
    def test_local_constraints_and_tensor_product(self):
        bits, _, corr = graph_sources(3, 2, 0.46)
        v, z = 0.35, 0.06
        nu = z ** bits.sum(axis=1) / (1 + z) ** 6
        mu = v ** bits.sum(axis=1) * corr
        mu /= mu.sum()
        gain = 0.0
        for block in ((0, 1, 2), (3, 4, 5)):
            edges = [
                (i, j, (i + j) / 5, v * v * corr[(1 << i) + (1 << j)])
                for i, j in combinations(block, 2)
            ]
            mean, var, loggain = local_gain(z, edges)
            r = sum(
                b * (bits[:, i] * bits[:, j] - w * (1 - bits[:, i]) * (1 - bits[:, j]))
                for i, j, b, w in edges
            )
            self.assertAlmostEqual(-nu @ r, mean, 13)
            self.assertAlmostEqual(nu @ (r * r) - (nu @ r) ** 2, var, 13)
            outside = np.array([x for x in range(6) if x not in block])
            codes = bits[:, outside] @ (1 << np.arange(len(outside)))
            self.assertTrue(np.all(np.bincount(codes, weights=r * mu) >= -1e-14))
            self.assertGreater(loggain, 0.0)
            gain += loggain
        self.assertGreaterEqual(np.log(np.sum(mu * mu / nu)), gain)

    def test_radial_integral(self):
        with mp.workdps(32):
            A = 2 ** (mp.mpf(5) / 24) * mp.exp(3 * mp.diff(mp.zeta, -1))
            c, l = mp.mpf("1.048"), mp.mpf("2.9")
            R = (A / c**2) ** 4

            def integral(k):
                return mp.quad(
                    lambda t: (
                        (mp.pi * l**2 - 4 * l * t + t * t)
                        * t
                        * ((R / t) ** mp.mpf(".25") - 1) ** k
                    ),
                    [0, R],
                )

            J = c * c * integral(2)
            Q = integral(1)
            T = mp.quad(
                lambda t: 2 * mp.pi * t * ((R / t) ** mp.mpf(".25") - 1), [0, R]
            )
            d = mp.log1p(J * J / (J + 2 * c**3 * T * Q)) / l**2
            self.assertLess(abs(d - critical_gain(c, l, A)), mp.mpf("1e-24"))


if __name__ == "__main__":
    unittest.main()
