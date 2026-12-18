import unittest
from fractions import Fraction as F
from itertools import product
from math import exp
import numpy as np

from junction_series import local_table, junctions, junction_rectangle, evaluate, radii
from test_brick_series import torus_reference
from brick_series import mul
from junction_certificate import enclosure
from strip_bounds import bounds, half_log, magnetization


def sum_sectors(w, h, n, norm, grouped, periodic):
    edges = list(junctions(w, h, grouped, periodic))
    out = [(0, 0) for _ in range(n + 1)]
    for state in product(*[[(0, 0), *choices] for _, choices in edges]):
        charge = sum(z for _, z in state)
        if charge > n:
            continue
        mask = sum(x for x, _ in state)
        t = norm(0)
        for i in range(w * h):
            t = mul(t, norm((mask >> (12 * i)) & 255))
        p, m = out[charge]
        out[charge] = p + t[0], m + t[1]
    return out


class JunctionTest(unittest.TestCase):
    def test_rational_certificates(self):
        q = F(1, 16)
        for z, n in ((F(1, 4), 4), (F(1, 16), 3)):
            (p0, p1), (m0, m1) = enclosure(q, z, n, limit=n + 1)
            self.assertTrue(all(isinstance(v, F) for v in (p0, p1, m0, m1)))
            (a, _), (_, b) = bounds(6, q, z, bits=90)
            l, h = magnetization(6, q, z, bits=90, pairs=4)
            self.assertTrue(
                p0 <= F(half_log(a, False, 22)) <= F(half_log(b, True, 22)) <= p1
            )
            self.assertTrue(m0 <= l <= h <= m1)
        self.assertEqual(
            enclosure(q, F(1, 4), 2, limit=3), enclosure(q, F(1, 4), 2, limit=1)
        )

    def test_observables_and_zeros(self):
        for K, H in ((1.0, 0.4), (0.2, 0.6), (0.45, 0.7), (0.33, 0.08)):
            q, z = exp(-2 * K), exp(-2 * H)
            p, m = torus_reference(K, H)
            W, M0, norm = local_table(q, z)
            for grouped in (False, True):
                bound = radii(q, z)[grouped]
                arr = sum_sectors(1, 2, 4 if grouped else 8, norm, grouped, True)
                f, t = np.array(arr).T
                self.assertAlmostEqual(f.sum() * W**2 / p, 1.0, 12)
                self.assertAlmostEqual(M0 + t.sum() / (16 * f.sum()), m, 12)
                # Reciprocal roots in the unscaled activation variable.
                self.assertLessEqual(max(abs(np.roots(f))), bound + 1.0e-10)
        with self.assertRaises(ValueError):
            evaluate(0.33, 0.08, 2, True)

    def test_hyperedge_charge(self):
        W, M0, norm = local_table(F(1, 2), F(1, 3))
        for grouped in (False, True):
            direct = sum_sectors(3, 2, 3, norm, grouped, False)
            for limit in (1, 3):
                self.assertEqual(
                    direct, junction_rectangle(3, 2, 3, norm, grouped, limit)
                )

    def test_all_legs_and_colors(self):
        L = 6
        edges = list(junctions(L, L, True, True))
        color = lambda i: (i % L + 2 * (i // L)) % 3
        self.assertEqual(len(edges), 2 * L * L)
        mask = 0
        pairs = [0, 0, 0]
        cut = 0
        for (a, b, c), states in edges:
            self.assertEqual({color(a), color(b), color(c)}, {0, 1, 2})
            for j in (a, b):
                pairs[3 - color(j) - color(c)] += 1
                cut += (j % L < L // 2) != (c % L < L // 2)
            self.assertEqual(mask & states[2][0], 0)
            mask |= states[2][0]
        self.assertEqual(mask.bit_count(), 8 * L * L)
        self.assertEqual(pairs, [4 * L * L // 3] * 3)
        self.assertEqual(cut, 4 * L)

    def test_gauge(self):
        for q in (0.01, 0.41, 0.9):
            V = np.array([[1.0, q], [q, 1.0]])
            A = np.kron(V, V) * V.reshape(1, 4)
            inv = np.diag(1 / V.ravel()) @ np.kron(np.linalg.inv(V), np.linalg.inv(V))
            np.testing.assert_allclose(inv @ A, np.eye(4), rtol=0, atol=1.0e-13)

    def test_third_order(self):
        for K, H, p3, M3 in (
            (1.0, 0.4, 2.4001532219103066, 0.9996884356576435),
            (0.45, 0.7, 1.6072214475831654, 0.984478217261204),
        ):
            p, m, dp, dm = evaluate(K, H, 3, limit=4)
            self.assertAlmostEqual(p, p3, 11)
            self.assertAlmostEqual(m, M3, 11)


if __name__ == "__main__":
    unittest.main()
