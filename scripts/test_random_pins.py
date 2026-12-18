import math
import unittest

from random_pins import Pins


class RandomPinTest(unittest.TestCase):
    def test_derivatives(self):
        model = Pins(3, 3, 0.38)
        delta = 0.00001
        for v, a in ((0.06, 0.31), (0.31, 0.85), (0.93, 0.97)):
            r = model.report(v, a)
            vp, vm = (model.report(v + j * delta, a) for j in (1, -1))
            ap, am = (model.report(v, a + j * delta) for j in (1, -1))
            for key in ("M", "F"):
                self.assertAlmostEqual(
                    (vp[key] - vm[key]) / (2 * delta), r[key + "_v"], 7
                )
                self.assertAlmostEqual(
                    (ap[key] - am[key]) / (2 * delta), r[key + "_a"], 7
                )

    def test_averages_and_bounds(self):
        for K in (0.1, math.asinh(1) / 2, 0.75):
            model = Pins(3, 3, K)
            for a in (0.15, 0.5, 1.0):
                fixed = model.local(a)
                for v in (0.05 * a, 0.5 * a, 0.999 * a):
                    r = model.report(v, a, fixed)
                    pure = model.report(v, v)
                    f, m = pure["F"], pure["M"]
                    self.assertAlmostEqual(r["ann_M"], m, 12)
                    self.assertAlmostEqual(r["ann_F"], f, 12)
                    self.assertLessEqual(m / (1 + (a - v) * m), r["M"] + 1e-12)
                    self.assertLessEqual(r["M"], m + 1e-12)
                    self.assertLessEqual(f - r["F"], v * (a - v) * m / 2 + 1e-12)
                    self.assertLessEqual(r["F"], f + 1e-12)
                    self.assertLessEqual(
                        -r["M_a"], v * r["M_v"] * r["M"] / (1 + a * r["M"]) + 1e-12
                    )


if __name__ == "__main__":
    unittest.main()
