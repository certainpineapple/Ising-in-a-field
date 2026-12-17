"""Self-contained regressions for the interval evaluator."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb
from unittest import TestCase, main

from eval_local import KH, qX, expneg, atom_lower, calculate
from intervals import ln_bounds, decimal
from majority_envelope import select_support
from local_growth import Growth
from fold_field import field_coefficients, folded, enforce


class TestBounds(TestCase):
    def test_exponential(self):
        with localcontext() as ctx:
            ctx.prec = 105
            for z in (Q(0), Q(1, 1000000), Q(3, 4), Q(17, 8), Q(4), Q(22), Q(122)):
                l, h = expneg(z, 92)
                y = Q((-Decimal(z.numerator) / Decimal(z.denominator)).exp())
                self.assertTrue(0 <= l <= y <= h <= 1)
                self.assertLessEqual(h - l, Q(2, 1 << 92))

    def test_atom(self):
        for q in (Q(1, 4), Q(2, 5), Q(1, 2), Q(2, 3)):
            z = max(Q(0), 1 - (2 * q / (1 - q * q)) ** 4)
            a = atom_lower(q, 88)
            self.assertTrue(a**8 <= z < (a + Q(1, 1 << 88)) ** 8)

    def test_zero_field_anchor(self):
        # K=0.44, weak negative field. The first four moments alone give
        # about [0.0024,0.938] for |M|. This checks both new inequalities.
        d = KH("0.44", "-0.001", 4)
        self.assertTrue(-Q(882, 1000) < d["M"][0] < d["M"][1] < -Q(35, 1000))
        self.assertTrue(Q(9287, 10000) < d["p"][0] < d["p"][1] < Q(93, 100))
        self.assertTrue(0 < d["chi"][0] < d["chi"][1] < 469)

    def test_spin_flip(self):
        pos, neg = KH("0.25", "0.12", 3), KH("0.25", "-0.12", 3)
        for v in ("p", "chi"):
            self.assertEqual(pos[v], neg[v])
        a, b = pos["M"]
        self.assertEqual(neg["M"], (-b, -a))

    def test_saturation(self):
        for k, h in [("100", "0.5"), ("0.25", "100"), ("1e-40", "1e-19")]:
            out = KH(k, h, 2)
            a, b = out["M"]
            self.assertTrue(0 <= a <= b <= 1)
            self.assertTrue(0 <= out["chi"][0] <= out["chi"][1])
            self.assertGreaterEqual(out["p"][0], 2 * Q(k) + Q(h))

    def test_first_term_and_endpoints(self):
        for q in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
            d = calculate(q, Q(1, 5), 3, 60)[2]
            self.assertEqual(d[1], 1 - q**4)
            if not q:
                self.assertEqual(d, (1, 1, 1, 1))
            if q == 1:
                self.assertEqual(d, (1, 0, 0, 0))
            self.assertEqual(Growth(q).F(3), Growth(q, False).F(3))

    def test_reference_intervals(self):
        # Stored only as comparison targets. Independently obtained with the
        # 46-order tensor coefficients. They are never read by the evaluator.
        p = qX("1/2", "1/64", 5)
        for key, low, high in [
            ("p", "2.77357056980462", "2.77357056980463"),
            ("M", "0.99802565415868", "0.99802565415869"),
            ("chi", "0.00399162037440", "0.00399162037441"),
        ]:
            a, b = p[key]
            self.assertTrue(a < Q(low) < Q(high) < b)
            self.assertLess(b - a, Q(1, 10**7))

    def test_support_rounding(self):
        for t in (Q(1, 1000), Q(1, 5), Q(4, 7), Q(9, 10)):
            x = 1 - t * t
            for ratio in (Q(1, 3), Q(1, 10), Q(1, 40)):
                k, *bounds = select_support(4, x, t, ratio, 66, 160)
                self.assertTrue(4 <= k <= 160)
                a, b = ln_bounds(2, 110)
                lo, hi = ln_bounds(2 / (1 + t), 110)
                y = 1 - t
                for j in range(1, k):
                    f = Q(comb(2 * j, j), 4**j)
                    a -= f / (2 * j)
                    b -= f / (2 * j)
                    lo -= x**j * f / (2 * j)
                    hi -= x**j * f / (2 * j)
                    y -= t * f * x**j
                v = Q(comb(2 * k, k), 4**k)
                for i, (u, w) in enumerate(
                    [(a, b), (lo, hi), (y, y), (x**k, x**k), (v, v)]
                ):
                    self.assertTrue(bounds[2 * i] <= u <= w <= bounds[2 * i + 1])

    def test_strong_field_orders(self):
        old = None
        for n in (1, 2, 3, 4, 5):
            out = KH("0.5", "2", n)
            if old:
                for key, (a, b) in out.items():
                    self.assertTrue(old[key][0] <= a <= b <= old[key][1])
            old = out
        for k, e in [("p", 10), ("M", 9), ("chi", 8)]:
            a, b = old[k]
            self.assertLess(b - a, Q(1, 10**e))

    def test_decimal(self):
        for a in (Q(-2, 3), Q(1, 3), Q(1, 5), Q(0), Q(11)):
            self.assertTrue(Q(decimal(a, 5, False)) <= a <= Q(decimal(a, 5, True)))

    def test_spectral_atoms(self):
        # On each spectral atom both the polynomial and its derivative
        # admit independent closed formulas in cos(phi).
        for c in (Q(-1), Q(-3, 7), Q(0), Q(4, 5), Q(1)):
            d = tuple((2 * (1 + c)) ** j / comb(2 * j, j) for j in range(10))
            T = [Q(1), c]
            while len(T) < 11:
                T.append(2 * c * T[-1] - T[-2])
            coefs = field_coefficients(d, d)
            self.assertEqual(coefs[1:], [(-w, -w) for w in T[1:10]])
            for X in (Q(1, 32), Q(1, 2), Q(99, 100)):
                den = 1 + X * X - 2 * X * c
                p = (1 - X * X) / den
                dp = 4 * X * X / den + 4 * X * (1 - X * X) * (X - c) / (den * den)
                for m in (2, 4, 7, 10):
                    r = X**m
                    R = 1 + r * r - 2 * r * T[m]
                    dR = 4 * m * r * (T[m] - r)
                    _, u, v = folded(coefs[:m], X, X)
                    self.assertEqual(u, (p * R, p * R))
                    self.assertEqual(v, (p * dR + dp * R,) * 2)
                    self.assertLessEqual(abs(dp), 4 * X * p / (1 - X * X))

    def test_exact_limits_of_polynomial(self):
        for q in (Q(0), Q(1)):
            for X in (Q(1, 50), Q(1, 4), Q(2, 3), Q(99, 100)):
                t = (1 - X) / (1 + X)
                P = ln_bounds(1 + X, 130) if q else (Q(0), Q(0))
                M = t if q else Q(1)
                chi = 1 - t * t if q else Q(0)
                for n in (1, 3, 8):
                    d = (Q(1),) + (1 - q,) * n
                    data = {"M": (Q(0), Q(1)), "p": (Q(0), Q(1)), "chi": (Q(0), Q(1))}
                    v = enforce(data, d, d, (X, X), (Q(0), Q(0)))
                    self.assertTrue(v["p"][0] <= P[0] <= P[1] <= v["p"][1])
                    self.assertTrue(v["M"][0] <= M <= v["M"][1])
                    self.assertTrue(v["chi"][0] <= chi <= v["chi"][1])

    def test_hull_slopes(self):
        for L in (2, 3, 6, 19):
            for z in (Q(1, L + 1), Q(5, 2 * (L + 1)), Q(9, 10)):
                x = 1 - z
                for j in range(L, L + 60):
                    a = Q(comb(2 * j, j), 4**j * 2 * j)
                    R = lambda i: 2 * i * Q(comb(2 * i, i), 4**i) * x**i
                    S = lambda i: 2 * i * x**i * ((2 * i + 1) * z - 1)
                    self.assertEqual(R(j) - R(j + 1), a * S(j))
                    if 2 * (L + 1) * z >= 5:
                        self.assertTrue(S(j) >= S(j + 1) >= 0)
                    if (L + 1) * z >= 1:
                        self.assertGreaterEqual(j * x**j, (j + 1) * x ** (j + 1))

    def test_rejected_arguments(self):
        for args in [(0, 1), (-1, -1), (1, 0), (1, 1, 0), (1, 1, 1, 8)]:
            with self.assertRaises(ValueError):
                KH(*args)
        for args in [(1, 1), (0, Q(1, 3)), (Q(1, 3), 0), (-1, -1)]:
            with self.assertRaises(ValueError):
                qX(*args)


if __name__ == "__main__":
    main()
