"""Independent finite identities for the field filter and critical completions."""

from fractions import Fraction as F
from math import comb, factorial, prod
import unittest

from mpmath import mp

from chain_density import recover
from critical_series import CriticalSeries, critical_moments
from critical_signs import data, default_modes, diff, full, rf, row
from field_filter import evaluate, filtered, weights, zero_m
from inverse_generate import generate


def real(q):
    return mp.mpf(q.numerator) / q.denominator


class FieldSeries(unittest.TestCase):
    def test_exact_filter(self):
        fresh = recover(generate(6))
        for eta in (F(1, 4), F(2, 3)):
            for m in (1, 3, 6):
                w = weights(6, m, eta)
                for j, y in enumerate(w):
                    self.assertEqual(
                        y,
                        sum(
                            comb(j, l) * eta**l * (1 - eta) ** (j - l)
                            for l in range(min(j + 1, m))
                        ),
                    )
                for q in (F(2, 5), F(3, 5)):
                    p = filtered(q, 6, m, eta)
                    self.assertEqual(p, filtered(q, 6, m, eta, fresh))
                    target = max(0, 1 - (2 * q / (1 - q * q)) ** 4)
                    a, b = zero_m(q, 120)
                    self.assertLessEqual(a**8, target)
                    self.assertGreaterEqual(b**8, target)
                    self.assertLessEqual(b - a, F(1, 2**120))
                    for M0 in (a, b):
                        self.assertEqual(evaluate(p, 1, M0)["M"], M0)
                        self.assertEqual(evaluate(p, 0, M0)["M"], 1)
                        x = F(2, 7)
                        v = evaluate(p, x, M0)
                        pp = p + [M0 - sum(p)]
                        # h derivative acting on the pressure correction.
                        pder = [-pp[i] / (2 * i) for i in range(1, len(pp))]
                        self.assertEqual(
                            v["M"],
                            1
                            - 2
                            * sum(
                                (j + 1) * u * x ** (j + 1) for j, u in enumerate(pder)
                            ),
                        )
                        self.assertEqual(
                            v["chi"],
                            4
                            * sum(
                                (j + 1) ** 2 * u * x ** (j + 1)
                                for j, u in enumerate(pder)
                            ),
                        )

    def test_coefficient_identities(self):
        for s in [F(z, 15) for z in default_modes]:
            v = row(s, 55)
            for n in (0, 1, 6, 46):
                for j in range(9):
                    self.assertEqual(diff(v, n, j), v[n] * rf(1 - s, j) / rf(n + 1, j))
        for n in range(1, 35):
            beta = F(comb(2 * n, n), 4**n)
            for k in range(n):
                rk = (
                    (-1) ** k
                    * rf(F(1, 2), k)
                    / prod(n + F(1, 2) - i for i in range(1, k + 1))
                )
                self.assertEqual(rf(F(1, 2) - k, n) / factorial(n), beta * rk)

    def test_independent_inputs(self):
        with mp.workdps(100):
            total, a = data(46)
            S = 2 * (mp.asinh(1) + mp.log(2) / 2 - 2 * mp.catalan / mp.pi)
            self.assertTrue(real(total[0]) <= S <= real(total[1]))
            for u, (lo, hi) in zip(critical_moments(46), a, strict=True):
                self.assertTrue(real(lo) <= u <= real(hi))
            for z in default_modes:
                s = F(z, 15)
                lo, hi = full(s)
                value = mp.digamma(1) - mp.digamma(1 - real(s))
                self.assertTrue(real(lo) <= value <= real(hi))

    def test_critical_curve(self):
        with mp.workdps(90):
            for k in (2, 4, 6):
                f = CriticalSeries(46, k)
                self.assertEqual(f.solve(0)["p"], f.p0)
                for j, u in enumerate(f.a):
                    self.assertLess(abs(f.coefficient(j) - u), mp.mpf("1e-65"))
                for h in map(mp.mpf, ("1e-8", "0.01", "0.5", "2")):
                    vals = f.solve(h)
                    self.assertLess(abs(vals["p"] - f.p0 - vals["dp"]), mp.mpf("1e-65"))
                    for a, b in (("p", "M"), ("M", "chi")):
                        derivative = mp.diff(lambda z: f.solve(z)[a], h)
                        self.assertLess(
                            abs(derivative - vals[b]),
                            mp.mpf("1e-65") * max(1, abs(vals[b])),
                        )
                    self.assertGreater(vals["chi"], 0)


if __name__ == "__main__":
    unittest.main()
