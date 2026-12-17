"""Rational and modular checks of run probabilities and renewal weights."""

from fractions import Fraction as F
from pathlib import Path
import json
import unittest
import numpy as np
from itertools import product
from test_corner_equivalence import row
from corner_scalar import Angular
from corner_series import reference
from corner_boundary import check_leading, decode, make, recover, flat
from corner_renewal import Boundary, order, verify
from corner_root import enclose, coefficients, exp_minus_lower
from corner_values import saved, bounds


class BoundaryChecks(unittest.TestCase):
    def test_run(self):
        q = F(1, 2)
        Y = q * q
        alg = Angular(Y)
        U, f, _ = Boundary(q, 4).solve_boundary(8)
        check_leading(f, Y)
        for j in (1, 2, 3):
            for i in range(1, 4):
                z = sum(
                    (-Y) ** w.bit_count() * alg.ratio(i, 2 * i + j, w << i)
                    for w in range(1 << j)
                )
                self.assertEqual(z / (1 - Y) ** j, U[j][i])
        U0, f0, a = recover(flat(U))
        self.assertEqual(U, U0)
        self.assertEqual(f, f0)
        self.assertEqual(a, reference(q, 7))
        self.assertEqual(decode(make(q, 4))[1], flat(U))

    def test_strip_atom(self):
        # Pin the first spin directly in the spin sum, independently
        # compare with the smaller-width transfer and the gap.
        for q, x in [(0.6, 0.9), (0.32, 0.25), (0.8, 0.5)]:
            r = np.sqrt(1 - q * q)
            for m in range(2, 6):
                T = row(m, q, r, x)
                val, vec = np.linalg.eigh(T)
                small = row(m - 1, q, r, x)
                P = np.kron(np.diag([1.0, 0.0]), small)
                physical = np.zeros_like(T)
                V = [np.array([1.0, 0.0]), np.array([q, r])]
                for tail in product((0, 1), repeat=m - 1):
                    w = (0,) + tail
                    h = np.array([1.0])
                    for i in w:
                        h = np.kron(h, V[i])
                    weight = x ** sum(w) * q ** (
                        w[-1] + sum(a != b for a, b in zip(w, w[1:]))
                    )
                    physical += weight * np.outer(h, h)
                np.testing.assert_allclose(P, physical, atol=1.0e-14)
                B = physical / val[-1]
                z, W = np.linalg.eigh(B)
                self.assertLessEqual(z[-2], x * z[-1] + 1.0e-13)
                y = vec[:, -1]
                U = [y @ np.linalg.matrix_power(B, i) @ y for i in range(10)]
                U[0] = 1.0
                alpha = (y @ W[:, -1]) ** 2
                theta = 1 - (1 - x) * alpha
                f = [0.0]
                for j in range(1, 10):
                    f.append(U[j] - sum(f[i] * U[j - i] for i in range(1, j)))
                    self.assertGreaterEqual(f[j], -1e-13)
                    if j > 2:
                        self.assertLessEqual(f[j], z[-1] * theta * f[j - 1] + 2e-13)
                h = sum(f[j] / z[-1] ** j for j in range(1, 10))
                self.assertLessEqual(h, 1 + 1.0e-11)
                self.assertGreaterEqual(
                    h + theta / (1 - theta) * f[-1] / z[-1] ** 9, 1 - 1.0e-11
                )

    def test_boundary_certificate(self):
        obj = json.loads(
            (
                Path(__file__).resolve().parents[1] / "data" / "corner_boundary23.json"
            ).read_text(encoding="utf8")
        )
        q, R = decode(obj)
        U, f, a = recover(R)
        check_leading(f, q * q)
        self.assertEqual(a, reference(q, 23))
        for x in [F(1, 4), F(1, 2), F(9, 10)]:
            intervals = enclose(q, x, R)
            p = bounds(q, x, saved()[1])["p"]
            self.assertTrue(intervals["p"][0] < p[0] < p[1] < intervals["p"][1])
        obj["fields"][-1]["ratios"][0][1] += 1
        self.assertRaises(ValueError, decode, obj)
        obj["fields"][-1]["ratios"][0][1] -= 1
        obj["numerators"][4][-1] += 1
        self.assertRaises(ValueError, decode, obj)

    def test_tied_order_cancellation(self):
        q = F(1, 10)
        U, f, _ = Boundary(q, 4).solve_boundary(6)
        alg = Boundary(q, 4, 29)
        V, g, _ = alg.solve_boundary(6)
        check_leading(f, q * q)
        check_leading(g, alg.q**2 % 29, 29)
        verify(V, g, 29)
        self.assertEqual(order(f[4]), 6)
        self.assertEqual(order(g[4]), 7)
        self.assertEqual(g[4][7], 9)
        for exact, modular in ((U, V), (f, g)):
            self.assertEqual([[alg.cast(c) for c in row] for row in exact], modular)

    def test_interval_covers(self):
        # Sum all subsets of intervals independently for each length.
        first = F(5, 8)
        hs = [F(1, 5), F(1, 9), F(0), F(1, 17)]
        lower = coefficients(first, hs, 60, False)
        upper = coefficients(first, hs, 60, True)
        for n in range(1, len(hs) + 2):
            intervals = [(i, j) for i in range(n) for j in range(i + 1, n)]
            total = 0
            for mask in range(1 << len(intervals)):
                cuts = set()
                weight = first**n
                for index, (i, j) in enumerate(intervals):
                    if mask & (1 << index):
                        cuts.update(range(i, j))
                        weight *= hs[j - i - 1]
                if len(cuts) == n - 1:
                    total += weight
            self.assertLessEqual(lower[n], total)
            self.assertLessEqual(total, upper[n])
            self.assertLessEqual(upper[n] - lower[n], F(1, 1 << 60))

    def test_exponential_underflow(self):
        # The optional sharper tail bound must be skipped at zero.
        self.assertEqual(exp_minus_lower(F(100), 16), 0)
        q = F(1, 2)
        R = flat(Boundary(q, 2).solve_boundary(4)[0])
        report = enclose(q, F(999, 1000), R, bits=16)
        self.assertLessEqual(report["p"][0], report["p"][1])


if __name__ == "__main__":
    unittest.main()
