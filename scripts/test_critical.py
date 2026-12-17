"""Checks for algebraic approximants, including their own limiting amplitudes."""

from fractions import Fraction as F
import unittest
from mpmath import mp
from inverse_uniform import Critical, critical_data, mpq, mode
from inverse_sign import verify, critical_J, certify


class CriticalTests(unittest.TestCase):
    def test_rational_certificate(self):
        L, T, low = verify()
        self.assertGreater(low, F(24347, 100000))
        with mp.workdps(80):
            f = Critical()
            a, b, _, _ = critical_J()
            self.assertTrue(mpq(a) <= f.J <= mpq(b))
            self.assertTrue(mpq(L[0]) <= f.L <= mpq(L[1]))
            self.assertTrue(mpq(T[0]) <= f.T <= mpq(T[1]))
            self.assertTrue(mp.mpf("1.0589808") < f.amplitude < mp.mpf("1.0589809"))
            for k in range(2, 6):
                c, m = certify(k=k)
                self.assertGreater(m, F(2423, 10000))
                g = Critical(k=k)
                for (_, x, _), (u, v) in zip(g.modes, c):
                    self.assertTrue(mpq(u) <= x <= mpq(v))
                for j in range(k):
                    self.assertLess(
                        abs(
                            sum((2 * i + 1) ** j * t for i, t in enumerate(g.h))
                            + (-1) ** j * g.J
                            - 2 * (j == 0)
                        ),
                        mp.mpf("1e-56"),
                    )

    def test_modes_and_derivative(self):
        with mp.workdps(65):
            f = Critical()
            J, c = critical_data()
            p, q = [mode(s, 46, 8) for s in [F(15, 8), F(11, 4)]]
            for j in range(46):
                self.assertLess(
                    abs(f.h[j] + mpq(p[j]) * f.L + mpq(q[j]) * f.T - c[j]),
                    mp.mpf("1e-55"),
                )
            self.assertLess(abs(sum(f.h) + J - 2), mp.mpf("1e-55"))
            self.assertLess(
                abs(sum((2 * i + 1) * v for i, v in enumerate(f.h)) - J),
                mp.mpf("1e-55"),
            )
            for d in map(mp.mpf, ["1e-9", "0.08", "1.3"]):
                val, der = f.equation(d)
                self.assertGreater(val, 0)
                self.assertLess(
                    abs(mp.diff(lambda t: f.equation(t)[0], d) - der), mp.mpf("1e-50")
                )

    def test_limiting_amplitude(self):
        with mp.workdps(64):
            # A quadratic analytic remainder produces a relative h^(2/15)
            # correction for k=2. Its absence for k=3 is a stronger test.
            g = Critical()
            errors = []
            for z in ("1e-42", "1e-72"):
                h = mp.mpf(z)
                d, m = g.solve(h)
                errors.append(abs(m / h ** (mp.mpf(1) / 15) - g.amplitude))
            self.assertLess(abs(errors[0] / errors[1] - 10000), mp.mpf("1e-4"))
            f = Critical(k=3)
            h = mp.mpf("1e-72")
            d, m = f.solve(h)
            self.assertLess(
                abs(m / h ** (mp.mpf(1) / 15) - f.amplitude), mp.mpf("1e-22")
            )
            self.assertLess(abs(f.equation(d)[0] / h**2 - 1), mp.mpf("1e-30"))


if __name__ == "__main__":
    unittest.main()
