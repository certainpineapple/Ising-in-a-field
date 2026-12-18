"""Finite controls for the dyadic test, including both code conventions."""

import unittest
from fractions import Fraction as F

import mpmath as mp

from dyadic_witness import activity, deficit, spin_sum, dual_residual
from strip_bounds import bounds


def real(f):
    return mp.mpf(f.numerator) / f.denominator


class DyadicTests(unittest.TestCase):
    def test_activities(self):
        with mp.workdps(80):
            for t in (F(1, 10**6), F(3, 5), F(4, 1), F(55, 2), F(120)):
                a, b = activity(t)
                self.assertTrue(real(a) <= mp.exp(-2 * real(t)) <= real(b))
                self.assertLessEqual(b - a, F(2, 10**25))

    def test_free_control(self):
        with mp.workdps(60):
            # Cost of two parallel columns: log(1+exp(-c*t)).
            for s, r in (
                (mp.mpf(2) / 5, mp.mpf(3) / 5),
                (mp.mpf(5) / 4, mp.mpf(7) / 4),
            ):
                for c in (mp.mpf(2), mp.sqrt(3), mp.pi):
                    g = lambda t: mp.log1p(mp.exp(-c * t))
                    total = mp.fsum(
                        g(s * mp.mpf(2) ** i) - g(r * mp.mpf(2) ** i)
                        for i in range(-150, 10)
                    )
                    self.assertLess(abs(total - mp.log(r / s)), mp.mpf("1e-43"))

    def test_dual_normalization(self):
        # exp(-2t)=1/2 gives equal spin activities (1-1/2)/(1+1/2)=1/3.
        with mp.workdps(65):
            t = F(str(mp.log(2) / 2))
            low, high = dual_residual(t, 4, 60)
            (a, _), (_, d) = bounds(4, F(1, 3), F(1, 3), bits=80)
            physical = lambda x: (
                mp.log(real(x)) / 2 - 3 * mp.log(mp.cosh(mp.log(3) / 2)) - mp.log(2)
            )
            self.assertLess(abs(real(low) - physical(a)), mp.mpf("1e-15"))
            self.assertLess(abs(real(high) - physical(d)), mp.mpf("1e-15"))

    def test_weak_interaction(self):
        with mp.workdps(65):
            for s in (F(5, 4), F(7, 4)):
                lo, hi = spin_sum(s)
                value = mp.fsum(
                    t * mp.sech(t) ** 2
                    for t in (real(s) * mp.mpf(2) ** i for i in range(-170, 10))
                )
                self.assertTrue(real(lo) < value < real(hi))
            l, h = spin_sum(F(5, 4))
            a, b = spin_sum(F(7, 4))
            self.assertGreater(2 * (l - b), F(165, 10**6))
            self.assertLess(2 * (h - a), F(166, 10**6))

    def test_two_counterexamples(self):
        lo, hi = deficit()
        self.assertTrue(F(95, 100000) < lo <= hi < F(98, 100000))
        lo, hi = deficit(dual=True)
        self.assertTrue(-F(124, 100000) < lo <= hi < -F(122, 100000))


if __name__ == "__main__":
    unittest.main()
