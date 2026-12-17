"""Check loop coefficients, particle returns and field intervals."""

import unittest
from fractions import Fraction as F
from math import prod
import json
import loop_core as core
import loop_field as lens
import loop_disk as disk


class LoopTest(unittest.TestCase):
    def test_residues(self):
        self.assertEqual(core.check(core.read()), 60)

    def test_small_regeneration(self):
        table = core.read()
        for row in core.generate(5)["rows"]:
            self.assertEqual((row["N"], row["D"]), table[row["b"]])

    def test_height(self):
        table = json.loads(core.TABLE.read_text("ascii"))
        self.assertGreater(
            prod(table["primes"]), 2 * max(core.height(i) for i in range(2, 10))
        )
        for b, (N, D) in core.read().items():
            self.assertLessEqual(max(abs(v) for i, j, v in N), core.height(b))
            for r in [F(1, 2), F(3, 5), F(4, 7)]:
                top = sum(v * r**i for i, j, v in N if j == b - 2)
                self.assertEqual(
                    top,
                    b
                    * (r * r / (1 - r * r)) ** (b - 1)
                    * sum(v * r**i for i, v in enumerate(D)),
                )

    def test_symmetry(self):
        tbl = core.read()
        coeff = {}
        for b, (N, D) in tbl.items():
            for j in range(b - 1):
                for i in range(10):
                    h = sum(v for a, k, v in N if i == a and j == k)
                    coeff[i, b, j] = F(h, b) - sum(
                        v * coeff[i - l, b, j] for l, v in enumerate(D[1 : i + 1], 1)
                    )
        for (i, b, j), v in coeff.items():
            self.assertEqual(v, coeff.get((b, i, j), 0))
            if i < j + 2:
                self.assertEqual(v, 0)

    def test_moments(self):
        self.assertEqual(core.droplet(3, 3, 3), [1, 6, 38, 248])
        for q in range(3, 7):
            self.assertEqual(
                core.droplet(q, 2, 4), [1, 4 * (q - 1), 16 * (q - 1) ** 2 + 2]
            )

    def test_torus(self):
        u, r, s = F(1, 4), F(1, 11), F(1, 13)
        X, Y, Z = lens.physical(u, r, s)
        A = B = F(0)
        for state in range(512):
            d = [(state >> j) & 1 for j in range(9)]
            z = [F(2) if k else -F(1, 2) for k in d]
            v = u ** sum(d) / (1 + u) ** 9
            y = X ** sum(d)
            for edges, t, g in [
                (lambda j: (j // 3) * 3 + (j + 1) % 3, r, Y),
                (lambda j: (j + 3) % 9, s, Z),
            ]:
                m = 0
                for i in range(9):
                    j = edges(i)
                    m += d[i] != d[j]
                    v *= 1 + t * z[i] * z[j]
                self.assertEqual(m % 2, 0)
                y *= g ** (m // 2)
            A += v
            B += y
        self.assertEqual(A * ((1 + u) / ((1 + u * r) * (1 + u * s))) ** 9, B)

    def test_physical_pressure(self):
        for a, v in [(F(1, 16), F(9, 128)), (F(1, 8), F(5, 32)), (F(1, 5), F(17, 80))]:
            ell, ref = lens.compare(a, v, report=False)
            circ = disk.evaluate(*lens.isotropic(a, v))
            for k in ("p", "M"):
                ll, lh = ell[k]
                cl, ch = circ[k]
                x, y = ref[k]
                self.assertTrue(ll < cl <= x <= y <= ch < lh)
        arg = lens.isotropic(F(9999, 10000), F(99991, 100000))
        res = disk.evaluate(*arg)
        self.assertTrue(0 < res["M"][1] - res["M"][0] < F(13, 10**12))
        self.assertTrue(0 < res["p"][1] - res["p"][0] < F(44, 10**11))
        arg = lens.isotropic(F(1, 4), F(499, 1000))
        with self.assertRaises(ValueError):
            disk.evaluate(*arg)
        bad = lens.evaluate(*arg)
        self.assertTrue(F(99997, 100000) < bad["z"] < 1 and bad["ep"] > 100000)


if __name__ == "__main__":
    unittest.main()
