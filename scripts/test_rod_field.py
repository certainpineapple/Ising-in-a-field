"""Exact tests of the direct and inverse directional field evaluations."""

from fractions import Fraction as F
from math import comb
from unittest import TestCase, main
from rod_field import evaluate, rod_log, disc_radius, transform, map_point
from rod_resum import bounds
from rod_root import solve_root, cubert_lower
from pressure_inverse import load_table
from positive_spectrum import Spectral
from matching_moments import moments
from spectral_region import sharp


class Field(TestCase):
    def test_printed_boxes(self):
        direct = evaluate(F(1, 16), F(1, 16), F(1, 16), 5)[2]
        inverse = solve_root(5, F(1, 128), F(1, 64), F(1, 64))[1]
        for data, name, low, high in [
            (direct, "p", "2.7728346072", "2.7728346736"),
            (direct, "M", "0.9995045030", "0.9995046355"),
            (inverse, "p", "4.5054585811", "4.5054585818"),
            (inverse, "M", "0.9999961817", "0.9999961852"),
        ]:
            a, b = data[name]
            self.assertTrue(F(low) <= a <= b <= F(high))

    def test_transform(self):
        self.assertEqual(transform(8, F(1)), [0] + [1] * 8)
        for X in (F(1, 16), F(3, 7), F(2, 3)):
            d, x0 = disc_radius(X)
            self.assertTrue(X < x0 < 1)
            self.assertTrue(0 < map_point(F(3, 4), d) < 1)
            self.assertTrue(all(u >= 0 for u in transform(10, F(1, d))))
        self.assertEqual(map_point(F(1, 4), 2), F(16, 25))
        for q in (F(1000001, 1000000), F(3, 2), F(111)):
            self.assertTrue(1 < cubert_lower(q) ** 3 <= q)

    def test_decoupled_chain(self):
        # For Z=1 the leading horizontal eigenvalue satisfies
        # lambda^2 - (1+X)lambda + X/(1+eta)=0.
        X = F(1, 3)
        n = 6
        log = rod_log(n, X, F(1))
        lam = [F(1)]
        for i in range(1, n + 1):
            lam.append(sum(k * log[k] * lam[i - k] for k in range(1, i + 1)) / i)
            self.assertEqual(
                sum(lam[k] * lam[i - k] for k in range(i + 1))
                - (1 + X) * lam[i]
                + X * (-1) ** i,
                0,
            )

    def test_independent_physical_enclosure(self):
        q = F(1, 4)
        X = q * q
        coarse = evaluate(X, X, X, 5)[2]
        fine = Spectral(q, n=18, b=F(1)).solve(q, bits=100)
        d = [v * F(4**n, comb(2 * n, n)) for n, v in enumerate(moments(q, n=18))]
        fine["chi"] = sharp(d, (1 - X) / (1 + X))[1]
        for k, (lo, hi) in coarse.items():
            a, b = fine[k]
            self.assertTrue(lo <= a <= b <= hi and hi - lo < F(1, 10**6))

    def test_inverse_eval(self):
        r = F(1, 128)
        Y = F(1, 64)
        u, v = bounds(5, r, Y, Y, F(1, 10), F(3))
        tab = load_table()
        terms = [1] + [
            sum(c * (1 / Y - 1) ** k for k, c in enumerate(row)) * (Y * r) ** j
            for j, row in enumerate(tab[1:18], 1)
        ]
        # The residual from order 18 up is bounded on |x|=1/2
        # by the triangle bound |J|<=3/2 and the Lagrange formula.
        t = F(9, 2) * r / (1 - Y)
        err = F(3, 2) * t**18 / (1 - t)
        for (a, b), val in (
            (u, sum(terms)),
            (v, sum(i * c for i, c in enumerate(terms))),
        ):
            self.assertTrue(a <= val - err <= val + err <= b)

    def test_root(self):
        for x, y, z in ((128, 64, 64), (128, 64, 61), (65536, 64, 64)):
            X, Y, Z = F(1, x), F(1, y), F(1, z)
            ref = evaluate(X, Y, Z, 5)[2]
            _, res = solve_root(4, X, Y, Z, simple=x != 65536)
            for k in ("p", "M"):
                a, b = ref[k]
                l, h = res[k]
                self.assertTrue(l <= a <= b <= h and h - l < F(1, 10**5))

    def test_weak(self):
        for X in (F(1, 4), F(1, 2), F(4, 5)):
            Y, Z = F(1, 3), F(1, 5)
            direct_values = evaluate(X, Y, Z, 3)[2]
            root = solve_root(3, X, Y, Z)[1]
            for k in ("p", "M"):
                a, b = direct_values[k]
                l, h = root[k]
                self.assertTrue(max(l, a) <= min(b, h))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            evaluate(F(1, 2), F(1, 2), 0, 3)
        with self.assertRaises(ValueError):
            bounds(3, F(1, 2), F(1, 2), F(1, 2), F(1, 4), F(2))


if __name__ == "__main__":
    main()
