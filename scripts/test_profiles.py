"""Independent finite checks for short strips and weighted minors. All comparisons use fractions."""

import unittest
from itertools import product
from math import comb
from fractions import Fraction as F
from boundary_profiles import Strips, Selection, eye, mul, trace, physical, inverse
from tilted_profiles import TiltedStrips
from square_profiles import (
    automatic,
    compressed,
    marked_interval,
    power_trace,
    experiment,
)
from pair_bounds import trace_pair, evaluate_pair
from five_correction import scaled_solve, dyadic_solve, approx_trace, profile_trace

q, X = F(1, 2), F(1, 3)


def dense(n, q, X, tilted):
    """Construct the single-step fixed-boundary kernel by direct spin sums."""
    full = range(1 << n)

    def rot(x):
        return (x >> 1) | ((x & 1) << (n - 1))

    f = [X ** x.bit_count() for x in full]
    if not tilted:
        d = [f[x] * q ** (x ^ rot(x)).bit_count() for x in full]
        return d, [[q ** (x ^ y).bit_count() for y in full] for x in full]
    pairs = [
        [q ** ((x ^ z).bit_count() + (rot(x) ^ z).bit_count()) for z in full]
        for x in full
    ]
    return f, [
        [sum(a * b * c for a, b, c in zip(v, w, f)) for w in pairs] for v in pairs
    ]


def append(d, b):
    return [[x * c for x, c in zip(row, d)] for row in b]


def det(a):
    if not a:
        return F(1)
    return sum(
        (-1) ** i * c * det([r[:i] + r[i + 1 :] for r in a[1:]])
        for i, c in enumerate(a[0])
    )


class ProfileTests(unittest.TestCase):
    def test_fixed_boundaries_and_prefixes(self):
        for kind in (Strips, TiltedStrips):
            n = 3
            box = kind(n, q, X)
            d, L1 = dense(n, q, X, kind is TiltedStrips)
            L2 = mul(append(d, L1), L1)
            for j, pre in [(0, 0), (1, 1), (2, 2), (3, 5)]:
                cut = [u if i % (1 << j) == pre else F(0) for i, u in enumerate(d)]
                L4 = mul(append(cut, L2), L2)
                self.assertEqual(trace(append(cut, L1)), box.periodic(1, j, pre))
                self.assertEqual(trace(append(cut, L2)), box.periodic(2, j, pre))
                for x, y in [(0, 0), (1, 4), (3, 7), (5, 6)]:
                    self.assertEqual(L1[x][y], box.fixed(1, x, y))
                    self.assertEqual(L4[x][y], box.fixed(4, x, y, j, pre))

    def test_basis_weights_not_trivial(self):
        for kind in (Strips, TiltedStrips):
            box = kind(5, F(2, 5), F(5, 7))
            d, L1 = dense(5, box.q, box.X, kind is TiltedStrips)
            L2 = mul(append(d, L1), L1)
            for x, y in [(18, 21), (3, 29), (17, 0)]:
                self.assertEqual(box.fixed(2, x, y), L2[x][y])
            self.assertEqual(trace(append(d, L2)), box.periodic(2))

    def test_determinant_budget_every_step(self):
        for kind in (Strips, TiltedStrips):
            box = kind(4, q, X)
            b = Selection(box, 2, 1)
            d, _ = dense(4, q, X, kind is TiltedStrips)
            for k in range(1, 5):
                old = b.residual
                x = b.step()
                self.assertGreaterEqual(b.history[-1][1], b.residual)
                a = det(b.kernel(2)) * F(1, b.zs**k)
                bb = det(b.kernel(1)) * F(1, b.zt**k)
                self.assertGreaterEqual(a, old**k * bb)
                self.assertLessEqual(k * b.zs * old, b.zt**2)
                g = det(b.kernel(2))
                b.rows.pop()
                pivot = d[x] * g / det(b.kernel(2)) / b.zs
                score = box.periodic(1, 4, x) / b.zt
                self.assertGreaterEqual(pivot, old * score)
                b.rows.append(x)

    def test_finite_moments_and_purity(self):
        for kind in (Strips, TiltedStrips):
            n = 6
            data = trace_pair(n, q, X, kind is TiltedStrips)
            truex = 1 - (data[1][0] / data[0][0] ** 2) ** 2
            sel = Selection(kind(n, q, X), 2, 1)
            for k in (1, 3, 6):
                sel.select(F(0), k)
                out = physical(sel)
                for j, (z, m) in zip((3, 6), data):
                    a, b = sel.moments([j])[j]
                    self.assertLessEqual(a, z / sel.zs**j)
                    self.assertLessEqual(z / sel.zs**j, a + j * sel.residual)
                    self.assertLessEqual(abs(b - z * m / sel.zs**j), j * sel.residual)
                self.assertGreaterEqual(out["x_bound"], truex)
                self.assertLessEqual(
                    sel.box.max_width, 4 if kind is TiltedStrips else 3
                )

    def test_quadratic_error(self):
        for n, kind in product((4, 5, 6), (Strips, TiltedStrips)):
            sel = Selection(kind(n, q, X), 2, 1)
            data = trace_pair(n, q, X, kind is TiltedStrips)
            sel.select(F(0), min(n + 1, 5))
            out = compressed(sel)
            for j, (z, m) in zip((n, 2 * n), data):
                l, h = out[j]
                self.assertLessEqual(l, z)
                self.assertGreaterEqual(h, z)
                self.assertLessEqual(z - l, j * out["ratio"] * z)
            self.assertLessEqual(sel.box.max_width, 5 if kind is TiltedStrips else 4)

    def test_absolute_fallback_with_cap(self):
        n = 5
        for kind in (Strips, TiltedStrips):
            q0, x0 = F(1, 8), F(99, 100)
            sel = Selection(kind(n, q0, x0), 2, 1)
            self.assertFalse(sel.select(F(1, 1000), 1))
            c = compressed(sel)
            self.assertGreaterEqual(n * c["ratio"], 1)
            z = trace_pair(n, q0, x0, kind is TiltedStrips)[0][0]
            self.assertLessEqual(c[n][0], z)
            self.assertLessEqual(z, c[n][1])
            out = experiment(
                n,
                2,
                1,
                q0,
                x0,
                1,
                F(1, 1000),
                1,
                F(1, 10000),
                tilted=kind is TiltedStrips,
            )
            self.assertFalse(out["done"])
            self.assertLessEqual(out["p"][0], out["p"][1])
            self.assertLessEqual(out["M"][0], out["M"][1])

    def test_verified_solver_and_rounding(self):
        a = [[F(5, 7), F(2, 11)], [F(2, 11), F(4, 9)]]
        b = [[F(1, 19), F(1, 3)], [F(5, 8), F(2, 17)]]
        exact = mul(inverse(a), b)
        v, d = scaled_solve(a, b)
        self.assertEqual(exact, [[F(x, d) for x in row] for row in v])
        u, den, err = dyadic_solve(a, b, 18, 90)
        gap = max(
            sum(abs(x - F(y, den)) for x, y in zip(r, s)) for r, s in zip(exact, u)
        )
        self.assertLessEqual(gap, err)
        for j in range(1, 19):
            lo, hi = approx_trace(u, den, j, 90)
            m = power_trace(exact, j)
            self.assertLessEqual(lo - F(1, 1 << 90), m)
            self.assertGreaterEqual(hi + F(1, 1 << 90), m)

    def test_dyadic_tilted_strip(self):
        for n in (5, 6):
            rows = [0] + [1 << i for i in range(n)]
            z = profile_trace(n, 2, q, X, rows, True, 92)
            a = trace_pair(n, q, X, True)
            for j, value in [(n, a[0][0]), (2 * n, a[1][0])]:
                self.assertLessEqual(z[j][0], value)
                self.assertGreaterEqual(z[j][1], value)

    def test_zero_residual(self):
        box = Strips(3, q, X)
        sel = Selection(box, 2, 1)
        self.assertTrue(sel.select(F(0)))
        self.assertEqual(len(sel.rows), 8)
        self.assertEqual(sel.residual, 0)
        self.assertEqual(sel.moments([2])[2][0] * sel.zs**2, box.periodic(4))
        with self.assertRaises(StopIteration):
            sel.step()

    def test_preset_and_singular(self):
        b = Selection(TiltedStrips(4, q, X), 2, 1)
        with self.assertRaises(ValueError):
            b.specified([5, 10])
        self.assertEqual(b.rows, [])
        b.specified([0, 1, 2, 4, 8])
        self.assertEqual(len(b.rows), 5)
        self.assertGreater(b.residual, 0)

    def test_rational_power(self):
        a = [[F(2, 3), F(1, 5)], [F(5, 8), F(-1, 2)]]
        t = eye(2)
        for j in range(1, 9):
            t = mul(a, t)
            self.assertEqual(power_trace(a, j), trace(t))

    def test_interpolation_exact_and_tail(self):
        for n in range(2, 10):
            h = F(1, 100)
            for r in (1, 2, 5):

                def z(y):
                    return sum(comb(n, j) * (X * y) ** j for j in range(n + 1))

                v = {j: (z(1 + j * h),) * 2 for j in range(-r, r + 1)}
                l, u = marked_interval(n, r, h, v[0], v)
                self.assertLessEqual(l, (1 - X) / (1 + X))
                self.assertLessEqual((1 - X) / (1 + X), u)
                if 2 * r >= n:
                    self.assertEqual(l, u)

    def test_magnetic_and_thermodynamic(self):
        for tilted in (False, True):
            x = F(1, 12)
            out = experiment(
                6, 2, 1, q, x, 7, F(1, 10**10), 2, F(1, 1000), tilted=tilted, seed=1
            )
            data = trace_pair(6, q, x, tilted)
            m = data[0][1]
            self.assertLessEqual(out["square_m"][0], m)
            self.assertLessEqual(m, out["square_m"][1])
            cert = evaluate_pair(6, q, x, data, tilted)
            for k in ["p", "M"]:
                self.assertLessEqual(out[k][0], cert[k][1])
                self.assertLessEqual(cert[k][0], out[k][1])

    def test_relaxed_endpoint(self):
        out = automatic(6, 3, q, F(1, 12), tilted=True, threshold=1)
        self.assertTrue(out["done"])
        self.assertLessEqual(out["eps"], 2 * out["short_x"])
        self.assertGreaterEqual(out["eps"], out["short_x"])
        self.assertLessEqual(out["residual"], out["eps"])

    def test_automatic(self):
        x = F(1, 12)
        for tilt in (False, True):
            out = automatic(6, 3, q, x, tilted=tilt, negative=True)
            self.assertTrue(out["done"])
            self.assertLessEqual(out["eps"], out["short_x"])
            cert = evaluate_pair(6, q, x, trace_pair(6, q, x, tilt), tilt)
            self.assertLessEqual(out["p"][0], cert["p"][1])
            self.assertLessEqual(cert["p"][0], out["p"][1])
            self.assertLessEqual(out["M"][0], -cert["M"][0])
            self.assertLessEqual(-cert["M"][1], out["M"][1])


if __name__ == "__main__":
    unittest.main()
