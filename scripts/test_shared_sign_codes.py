import unittest
import numpy as np
from shared_sign_codes import (
    graph_sources,
    coefficients,
    enumerate_codes,
    direct_sign_sum,
)


class CodeTest(unittest.TestCase):
    def test_moment_and_sign_formulas(self):
        for K, v in ((0.23, 0.1), (0.44, 0.33), (0.81, 0.71)):
            bits, prob, corr = graph_sources(3, 2, K)
            c = coefficients(bits, corr, v)
            for r in (1, 2):
                rows, x = enumerate_codes(bits, c, r)
                np.testing.assert_allclose(
                    x.mean(axis=0), c.sum(axis=1) + ((1 << r) - 1) * c[:, 0], rtol=1e-11
                )
                np.testing.assert_allclose(
                    x.var(axis=0),
                    ((1 << r) - 1) * (c[:, 1:] ** 2).sum(axis=1),
                    rtol=1e-11,
                )
                for i in (0, 1, 2, 15, len(rows) // 2, len(rows) // 3, -1):
                    np.testing.assert_allclose(
                        direct_sign_sum(bits, prob, v, rows[i]),
                        x[i],
                        rtol=0,
                        atol=1e-11,
                    )

    def test_bilayer(self):
        bits, prob, corr = graph_sources(3, 2, 0.42)
        v = 0.26
        w = coefficients(bits, corr, v)[0]
        spin = 1.0 - 2 * bits
        product = np.prod(1 + v * v * spin[None, :, :] * spin[:, None, :], axis=2)
        self.assertAlmostEqual(float(w @ w), float(prob @ product @ prob), 12)


if __name__ == "__main__":
    unittest.main()
