import unittest
from fractions import Fraction as F
from itertools import product
from five_tori import weights, traces, bounds, from_couplings, first_coefficient
from check_five_tori import rank_count_3, check_series
from projection_bounds import bounds as older


class TestFiveTori(unittest.TestCase):
    def test_orbits(self):
        self.assertEqual(sum(weights.values()), 1)
        for x, y in ((1, 0), (1, 1), (2, 0), (2, 1), (3, 0)):
            total = 0
            for i, j in ((x, y), (y, x)):
                for a, b in product((-1, 1), repeat=2):
                    total += sum(
                        w
                        for k, w in weights.items()
                        if (j * b - (k[0] == "D") * i * a) % int(k[1]) == 0
                    )
            self.assertEqual(total, -16 if x == 3 else 0)

    def test_rank2_graphs(self):
        self.assertEqual(rank_count_3(False), {(8, 9): 1, (9, 10): 28, (9, 11): 4})
        self.assertEqual(rank_count_3(True), {(8, 9): 2, (9, 10): 64, (9, 11): 8})

    def test_coefficients(self):
        for m, q, ans in [
            (3, F(1, 2), F(-256, 9)),
            (3, F(2, 3), F(-130, 9)),
            (4, F(1, 2), F(-175, 3)),
            (5, F(2, 3), F(-664, 15)),
        ]:
            self.assertEqual(check_series(m, q), ans)

    def test_transfer(self):
        m = 3
        q, X = F(2, 5), F(4, 7)
        out = traces(m, q, X)
        N = 1 << m
        a, b = q.numerator, q.denominator
        v, t = X.numerator, X.denominator
        den = b ** (2 * m) * t**m

        def distance(z, w):
            return (z ^ w).bit_count()

        def rot(w):
            return (w >> 1) | ((w & 1) << (m - 1))

        def entry(i, j, diag):
            k = distance(i, j) + distance(j, rot(i if diag else j))
            c = j.bit_count()
            return a**k * b ** (2 * m - k) * v**c * t ** (m - c)

        for typ in ("D", "R"):
            T = [[entry(i, j, typ == "D") for j in range(N)] for i in range(N)]
            col = list(zip(*T))
            A = [[int(i == j) for j in range(N)] for i in range(N)]
            for h in range(1, 4 * m + 1):
                A = [[sum(a0 * b0 for a0, b0 in zip(row, c)) for c in col] for row in A]
                key = typ + str(h // m)
                if h % m or key not in out:
                    continue
                z = sum(A[i][i] for i in range(N))
                mag = sum(A[i][i] * (m - 2 * i.bit_count()) for i in range(N))
                self.assertEqual(out[key], (F(z, den**h), F(mag, m * z)))

    def test_enclosures(self):
        for q, x in ((F(1, 2), F(1, 5)), (F(3, 5), F(5, 6)), (F(1, 4), F(1, 20))):
            z = [bounds(4, q, x), bounds(5, q, x), older(5, q, x)]
            for key in ("p", "M"):
                self.assertLessEqual(
                    max(a[key][0] for a in z), min(a[key][1] for a in z)
                )

    def test_spin_flip(self):
        for fn, k, h, negative in (
            (bounds, F(1, 2), F(1, 3), True),
            (from_couplings, ".28", ".8", False),
        ):
            a = fn(4, k, h)
            b = fn(4, k, h, negative=True) if negative else fn(4, k, "-" + h)
            self.assertEqual(a["p"], b["p"])
            self.assertEqual(a["M"], tuple(-x for x in reversed(b["M"])))

    def test_schwarz_constant(self):
        for m in (3, 4, 7, 21):
            for j in range(1, 37):
                self.assertTrue(0 < 3 * m * first_coefficient(m, F(j, 37)) < 12)

    def test_top(self):
        import json
        from pathlib import Path
        from five_endpoint import compute
        from five_independent import five as below

        tab = json.loads(
            (
                Path(__file__).resolve().parents[1] / "data" / "pressure46.json"
            ).read_text("utf8")
        )["rows"]
        for m in range(3, 7):
            self.assertEqual(compute(m), tab[: 3 * m + 1])
            self.assertEqual(below(m, 3 * m - 1), tab[: 3 * m])

    def test_domain(self):
        with self.assertRaises(ValueError):
            bounds(2, F(1, 2), F(1, 2))
        with self.assertRaises(ValueError):
            bounds(4, F(1, 2), F(1))
        with self.assertRaises(ValueError):
            from_couplings(4, "0.1", "0")


if __name__ == "__main__":
    unittest.main()
