"""Finite checks of deletion increments, row kernels and torus seams."""

import unittest
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod

import numpy as np
from five_tori import traces


class RenewalTests(unittest.TestCase):
    def test_group_sums(self):
        # Charge vertices 0,1 to a first straight piece, 2,3,4 to its successors.
        pieces = (3, 4, 8, 16)
        adj = [(5 * i + j, 5 * i + j + 1) for i in range(2) for j in range(4)]
        adj += [(i, 5 + i) for i in range(5)]
        for q, X in ((F(1, 2), F(1, 3)), (F(3, 5), F(2, 3))):

            @lru_cache(None)
            def square(deleted):
                edges = [(i, j) for i, j in adj if not ((1 << i | 1 << j) & deleted)]
                N = 10 - deleted.bit_count()
                z = sum(
                    X ** x.bit_count()
                    * q ** sum(((x >> i) ^ (x >> j)) & 1 for i, j in edges)
                    for x in range(1024)
                    if not x & deleted
                )
                return z * z / (q ** len(edges) * X**N)

            def deletion(v):
                return 2 ** v.bit_count() * square(v) / square(0)

            def h(i, j):
                def phi(k):
                    past = sum(pieces[i - k : i])
                    return deletion(past | pieces[i]) / deletion(past)

                return phi(j) - (phi(j - 1) if j else 0)

            n = len(pieces)

            @lru_cache(None)
            def single(a, b):
                total = F()
                for look in product(*(range(i - a + 1) for i in range(a, b))):
                    if not all(
                        any(i - j < s <= i for i, j in enumerate(look, a))
                        for s in range(a + 1, b)
                    ):
                        continue
                    val = prod(h(i, j) for i, j in enumerate(look, a))
                    self.assertGreaterEqual(val, 0)
                    total += val
                return total

            sums = [F(1)]
            for b in range(1, n + 1):
                sums.append(sum(sums[a] * single(a, b) for a in range(b)))
                self.assertEqual(sums[b], deletion(sum(pieces[:b])))
            self.assertGreater(single(0, n), 0)

    def test_transfer_and_seam(self):
        q, X = F(1, 2), F(1, 3)
        for n in (3, 4, 5):
            a = np.arange(2**n)
            spins = 1 - 2 * ((a[:, None] >> np.arange(n)) & 1)
            down = (spins < 0).sum(axis=1)
            changes = (spins != np.roll(spins, 1, axis=1)).sum(axis=1)
            local = np.sqrt(float(q) ** changes * float(X) ** down)
            T = (
                local[:, None]
                * local[None, :]
                * float(q) ** ((n - spins @ spins.T) // 2)
            )
            vals, vecs = np.linalg.eigh(T)
            self.assertGreater(vals[0], 0)
            v = np.abs(vecs[:, -1])
            P = T * v[None, :] / (vals[-1] * v[:, None])
            nu = v * v
            np.testing.assert_allclose(P.sum(axis=1), 1, atol=1e-12)
            Q = P - nu[None, :]
            for l in range(1, 4):
                rel = np.linalg.matrix_power(P, l) / nu[None, :] - 1
                hs = np.sum(nu[:, None] * nu[None, :] * rel**2)
                self.assertAlmostEqual(
                    hs, sum((vals[:-1] / vals[-1]) ** (2 * l)), places=11
                )
                np.testing.assert_allclose(
                    np.linalg.matrix_power(Q, l), rel * nu[None, :], atol=2e-14
                )
            raw = traces(n, q, X)
            self.assertAlmostEqual(sum(vals**n), float(raw["R1"][0]), places=11)
            self.assertAlmostEqual(sum(vals ** (2 * n)), float(raw["R2"][0]), places=11)
            phase = np.exp(2j * np.pi / n)
            # Resolve every sector and use its character in shifted traces.
            rotate = (a * 2) % (2**n) + (a >> (n - 1))
            shift = np.eye(2**n)[rotate]
            mats = [np.linalg.matrix_power(shift, i) for i in range(n)]
            blocks = []
            for k in range(n):
                project = sum(phase ** (k * i) * x for i, x in enumerate(mats)) / n
                self.assertLess(np.linalg.norm(project @ T - T @ project), 1e-11)
                blocks.append(np.trace(project @ np.linalg.matrix_power(T, n)))
            for d in range(n):
                direct = np.trace(np.linalg.matrix_power(T, n) @ mats[d])
                result = sum(phase ** (-k * d) * x for k, x in enumerate(blocks))
                self.assertLess(abs(result - direct), 1e-11)
            # D2 via independent axial transfer of width 2n for the two smaller cases.
            if n <= 4:
                states = range(1 << (2 * n))
                doubled = np.array(
                    [[1 - 2 * ((x >> i) & 1) for i in range(2 * n)] for x in states]
                )
                tw = np.sqrt(
                    float(q) ** (doubled != np.roll(doubled, 1, axis=1)).sum(axis=1)
                    * float(X) ** (doubled < 0).sum(axis=1)
                )
                U = (
                    tw[:, None]
                    * tw[None, :]
                    * float(q) ** ((2 * n - doubled @ doubled.T) // 2)
                )
                changed = [(x >> n) | ((x & ((1 << n) - 1)) << n) for x in states]
                self.assertAlmostEqual(
                    sum(np.linalg.matrix_power(U, n)[states, changed]),
                    float(raw["D2"][0]),
                    places=11,
                )


if __name__ == "__main__":
    unittest.main()
