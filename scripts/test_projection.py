"""Independent finite checks for the cylinder and the double-cover projection."""

from fractions import Fraction as F
from itertools import product
import math
import unittest
import check_projection as cp
import projection_bounds as pb


def brute(n, h, twist=0, diagonal=False):
    """Build graph as a list of undirected edges, then enumerate all spins."""
    edges = []
    for t in range(h):
        for j in range(n):
            u = t * n + j
            v = ((t + 1) % h) * n
            offset = -twist if t == h - 1 else 0
            edges.append((u, v + (j + offset) % n))
            if not diagonal:
                edges.append((u, t * n + (j + 1) % n))
            else:
                edges.append((u, v + (j + offset + 1) % n))
    d = {}
    for x in range(1 << (n * h)):
        walls = sum(((x >> u) ^ (x >> v)) & 1 for u, v in edges)
        idx = (x.bit_count(), walls)
        d[idx] = d.get(idx, 0) + 1
    return d


class TestProjection(unittest.TestCase):
    def test_blocks_and_seam(self):
        for n in (3, 4):
            K, H = 0.372, 0.115
            s = cp.observe(n, K, H)
            for twist, key, key_m in ((0, "pt", "mt"), (n // 2, "ps", "ms")):
                Z = M = 0.0
                for (a, w), count in brute(n, n, twist).items():
                    v = count * math.exp(-2 * (K * w + H * a))
                    Z += v
                    M += v * (1 - 2 * a / (n * n))
                self.assertAlmostEqual(s[key], 2 * K + H + math.log(Z) / (n * n), 13)
                self.assertAlmostEqual(s[key_m], M / Z, 13)

    def test_momentum(self):
        from cylinder_check import spectrum

        for n in (4, 5, 6, 7):
            K, H = 0.28, 0.08
            p, m, t = spectrum(n, K, H)
            obs = cp.observe(n, K, H)
            self.assertAlmostEqual(obs["p"], p, 12)
            self.assertAlmostEqual(obs["M"], m, 12)
            self.assertAlmostEqual(obs["tau"], t, 11)
            self.assertLess(obs["tau"], min(obs["bands"][1:]))

    def test_integer(self):
        for kind in ("torus", "diagonal"):
            n, h = 3, 4
            q = F(2, 3)
            hist = brute(n, h, 0, kind == "diagonal")
            p = [F(0)] * (n * h + 1)
            for (a, d), count in hist.items():
                p[a] += count * q**d
            calc = cp.exact(n, h, q, n * h, kind)
            self.assertEqual(tuple(x / (n * h) for x in cp.log_coeff(p)), calc)

    def test_first_mixed(self):
        for n, q in product((3, 4), (F(1, 2), F(2, 3))):
            d = 2 * n - 1
            p, c, t, r, g = cp.series(n, q)
            Y = q * q
            self.assertEqual(p[1], Y**2)
            self.assertEqual(p[2], 2 * Y**3 - F(5, 2) * Y**4)
            for j in range(1, d):
                self.assertEqual(2 * c[j] - t[j], p[j])
                self.assertEqual(2 * r[j] + g[j] - t[j], 2 * p[j])
            self.assertTrue(all(g[j] == p[j] and r[j] == c[j] for j in range(1, 2 * n)))
            B = Y ** (2 * n - 2) * (1 - Y) ** (2 * n)
            self.assertEqual(2 * c[d] - t[d] - p[d], -B)
            self.assertEqual((2 * r[d] + g[d] - t[d]) / 2 - p[d], -B / 2)
            self.assertEqual(c[n] - p[n], (Y * (1 - Y)) ** n / n)
            self.assertEqual(
                g[2 * n] - p[2 * n],
                F(math.comb(2 * n, n) + 1, n) * (Y * (1 - Y)) ** (2 * n),
            )

    def test_bound_intersections(self):
        for q, z in ((F(1, 2), F(1, 5)), (F(2, 3), F(1, 3))):
            a = pb.bounds(4, q, z)
            b = pb.bounds(5, q, z)
            for key in ("p", "M"):
                self.assertLess(max(a[key][0], b[key][0]), min(a[key][1], b[key][1]))
            lo, hi = pb.bounds(4, q, z, negative=True)["M"]
            self.assertEqual(a["M"], (-hi, -lo))

    def test_log_bound(self):
        from decimal import Decimal, localcontext

        with localcontext() as ctx:
            ctx.prec = 90
            for x in (F(1, 123456), F(1), F(1048575, 7), F(73758444, 284751)):
                lo, hi = pb.ln_bounds(x)
                true = F((Decimal(x.numerator) / x.denominator).ln())
                self.assertLessEqual(lo, true)
                self.assertLessEqual(true, hi)
                self.assertLess(hi - lo, F(1, 2**75))

    def test_shared_label(self):
        for prime in (2, 3, 5):
            vec = list(product(range(prime), repeat=2))
            tests = [(1, t) for t in range(prime)] + [(0, 1)]
            for v, w in product(vec, repeat=2):
                cnt = sum(
                    all((a * x + b * y) % prime == 0 for x, y in (v, w))
                    for a, b in tests
                )
                rank = (
                    0
                    if v == w == (0, 0)
                    else 1
                    if (v[0] * w[1] - v[1] * w[0]) % prime == 0
                    else 2
                )
                self.assertEqual(cnt, (prime + 1, 1, 0)[rank])

    def test_fkg_masks(self):
        # Base 3 x 3. The diagonal and axial double covers have 18 vertices.
        n = 3
        h0 = brute(n, n)
        ha = brute(n, 2 * n)
        hd = brute(n, 2 * n, 0, True)
        for q, z in product((F(1, 2), F(3, 4)), (F(1, 2), F(4, 5))):

            def full(hist):
                return sum(count * q**d * z**a for (a, d), count in hist.items())

            a, b, c = map(full, (h0, ha, hd))
            self.assertEqual([x[0] for x in pb.partition_data(n, q, z)], [a, b, c])
            for h, (total, mu) in zip((h0, ha, hd), pb.partition_data(n, q, z)):
                N = max(x[0] for x in h)
                moment = sum(
                    (N - 2 * i) * count * q**j * z**i for (i, j), count in h.items()
                )
                self.assertEqual(mu, moment / (N * total))
            self.assertGreater(c * a * a, b * b)
            self.assertLess(b, a * a)
            self.assertLess(c, a * a)


if __name__ == "__main__":
    unittest.main()
