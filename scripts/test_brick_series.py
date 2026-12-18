from fractions import Fraction as F
from itertools import product
import math
import unittest
import numpy as np

from brick_series import (
    block,
    parameters,
    beta,
    bonds,
    brute_rectangle,
    density,
    evaluate,
    mul,
)
from sparse_brick import rectangle, selector, accepts, choices


def torus_bricks(K, H):
    """Two 4x2 blocks on the 4x4 torus. Includes horizontal self-edges."""
    q, x, c, d, e, u = parameters(K, H)
    w0, m0, norm = block(q, c, d, e)
    entries = []
    for j in range(2):
        for k in (0, 1):
            entries.append((j, 2 + k, j, k))
            entries.append((j, 10 + k, 1 - j, 4 + k))
            entries.append((j, 8 + k, 1 - j, 6 + k))
    z, m = 0.0, 0.0
    for bits in range(1 << 12):
        flags = [0, 0]
        for t, (i, v, j, s) in enumerate(entries):
            if bits & (1 << t):
                flags[i] |= 1 << v
                flags[j] |= 1 << s
        a, b = mul(norm(flags[0]), norm(flags[1]))
        z += a * u ** bits.bit_count()
        m += b * u ** bits.bit_count()
    return z * w0**2 / (1 + c * c * u) ** 4 / (1 + d * e * u) ** 8, m0 + m / (16 * z)


def torus_reference(K, H):
    s = ((np.arange(65536)[:, None] >> np.arange(16)) & 1).reshape(-1, 4, 4)
    cuts = sum(
        np.count_nonzero(s != np.roll(s, 1, axis=i), axis=(1, 2)) for i in (1, 2)
    )
    down = s.sum(axis=(1, 2))
    z = np.exp(-2 * (K * cuts + H * down))
    return z.sum(), 1 - (z * down).sum() / (8 * z.sum())


class BrickTest(unittest.TestCase):
    def test_bond_factors(self):
        for K, H in ((0.02, 0.04), (0.1, 0.6), (0.4, 0.5), (0.8, 2), (0.44, 0.001)):
            q, x, c, d, e, u = parameters(K, H)
            self.assertLess(H / 2, x)
            self.assertLess(x, 2 * H / 3)
            self.assertLess(u, math.exp(-2 * beta(q, H / 2, H / 2)))
            for y, z, a, b in ((x, x, c, c), (H - x, H, d, e)):
                lhs = np.array([[1 + a * b * u, b + a * u], [a + b * u, a * b + u]]) / (
                    1 + a * b * u
                )
                rhs = np.array(
                    [
                        [1, q * math.exp(-2 * z)],
                        [q * math.exp(-2 * y), math.exp(-2 * (y + z))],
                    ]
                )
                np.testing.assert_allclose(lhs, rhs, atol=2e-15, rtol=2e-13)

    def test_torus(self):
        for K, H in ((0.08, 0.33), (0.48, 0.08), (0.7, 1.14)):
            np.testing.assert_allclose(
                torus_bricks(K, H), torus_reference(K, H), rtol=2e-13, atol=3e-14
            )

    def test_selector(self):
        for length in (2, 3, 6, 8, 11):
            gaps = choices(length)
            rules = [selector(length, g) for g in gaps]
            for values in product(range(3), repeat=len(gaps)):
                accepted = []
                for index, (charges, path) in enumerate(rules):
                    totals = tuple(
                        sum(charges[g][j] * v for g, v in zip(gaps, values))
                        for j in range(len(path))
                    )
                    if accepts(path, totals):
                        accepted.append(index)
                self.assertEqual(len(accepted), 1)
                self.assertLessEqual(values[accepted[0]] * len(gaps), sum(values))

    def test_exact_rectangles(self):
        _, _, norm = block(F(1, 2), F(2, 7), F(1, 3), F(1, 5))
        for w, h, n in ((1, 3, 3), (3, 2, 3), (3, 3, 2), (4, 2, 2)):
            stats = {}
            out = rectangle(w, h, n, norm, limit=1, stats=stats)
            self.assertEqual(out, brute_rectangle(w, h, n, norm))
            self.assertGreater(stats["sectors"], 0)
            self.assertEqual(out, rectangle(w, h, n, norm, limit=max(w, h)))
        a = density(2, norm, rectangle)
        self.assertEqual(a, density(2, norm, brute_rectangle))
        self.assertIsInstance(a[2][0], F)

    def test_field_interval(self):
        k = math.log(2) / 2
        p, M, dp, dM = evaluate(k, -k, 2)
        self.assertLess(p - dp, 1.0783391221818286)
        self.assertGreater(p + dp, 1.0783391222198928)
        self.assertLess(-M - dM, 0.90174927410526374)
        self.assertGreater(-M + dM, 0.90174931067813869)
        self.assertLess(abs(p - 1.077899967057058), 1.0e-12)

    def test_no_port_duplication(self):
        for w, h in ((2, 3), (5, 5)):
            links = bonds(w, h)
            ports = [(i, p) for i, p, _, _ in links] + [(i, p) for _, _, i, p in links]
            self.assertEqual(len(ports), len(set(ports)))
            self.assertEqual(
                len(links), 2 * ((w - 1) * h + w * (h - 1) + (w - 1) * (h - 1))
            )


if __name__ == "__main__":
    unittest.main()
