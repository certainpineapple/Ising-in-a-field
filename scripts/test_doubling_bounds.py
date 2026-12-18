"""Independent finite checks for the doubling and correlation-length bounds."""

import unittest
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import doubling_bounds as db
import length_bounds as lb
from five_tori import traces, evaluate
from projection_bounds import ln_bounds


@lru_cache(None)
def tr(n, q, x):
    return traces(n, q, x)


def exact_box(w, d, q, x, diag):
    """All physical spins with every exterior spin positive. No row transfers."""
    b = w // 2
    if diag:
        positions = [
            ((u + v) // 2, (u - v) // 2)
            for u in range(2 * d + 1)
            for v in range(-2 * b, 2 * b + 1)
            if (u + v) % 2 == 0
        ]
        end = (d, d)
    else:
        positions = [(u, v) for u in range(d + 1) for v in range(-b, b + 1)]
        end = (d, 0)
    p = {site: i for i, site in enumerate(positions)}
    N = len(p)
    edges = []
    for (i, j), k in p.items():
        for y in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
            if y not in p or p[y] > k:
                edges.append((k, p.get(y, N)))
    # The extra index N stands for all fixed positive exterior spins.
    a, c = q.numerator, q.denominator
    g, h = x.numerator, x.denominator
    W = [[0, 0], [0, 0]]
    for s in range(1 << N):
        n = s.bit_count()
        E = sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
        W[(s >> p[0, 0]) & 1][(s >> p[end]) & 1] += (
            a**E * c ** (len(edges) - E) * g**n * h ** (N - n)
        )
    (v, t), (u, z) = W
    return F(4 * (v * z - t * u), (v + t + u + z) ** 2)


class TestDoubling(unittest.TestCase):
    def test_moment(self):
        for spec in product(range(4), repeat=4):
            if not any(spec):
                continue

            def g(k):
                return F(sum(i**k for i in spec) ** 2, sum(i ** (2 * k) for i in spec))

            u = g(1) - 1
            target = 1 - 1 / g(2)
            self.assertLessEqual(target, u * u / 2)
            if sum(x > 0 for x in spec) <= 2:
                self.assertEqual(target, u * u / 2)
            if u * u < 2:
                self.assertLessEqual(g(2) - 1, db.square_bound(u))

    def test_constants(self):
        for i in range(1, 101):
            x = F(i, 400)
            v, y = db.double_step(x)
            self.assertLessEqual(v, x * x)
            self.assertLessEqual(y, F(15, 4) * x * x)
            C, S = db.tail(x, bits=110)
            self.assertTrue(C <= 2 * x * x and S <= 5 * x * x / (1 - (15 * x / 4) ** 2))

    def test_four_cover_and_derivative(self):
        for m, q, x in [
            (3, F(1, 2), F(1, 5)),
            (3, F(2, 3), F(9, 10)),
            (3, F(9, 10), F(99, 100)),
            (4, F(1, 2), F(1, 3)),
        ]:
            a, b = tr(m, q, x), tr(2 * m, q, x)
            (T, mt), (R, mr), (G, mg), (D, md) = [
                a[k] for k in ("R1", "R2", "D2", "D4")
            ]
            (T2, m2), (R2, _), (G2, _), (D2, _) = [
                b[k] for k in ("R1", "R2", "D2", "D4")
            ]
            s = db.seeds(a)
            self.assertIsNotNone(s)
            F0, u, w = s
            self.assertLessEqual(F0, T2)
            self.assertLessEqual(max(mr, mg), m2)
            self.assertLessEqual(m2, min(mg * G**2, mr * R**2) / T2)
            self.assertGreaterEqual(2 * m2 * T2, 2 * R**2 * mr + G**2 * mg - T**4 * mt)
            self.assertGreaterEqual(lb.initial_seed(a, True), D**2 / G2 - 1)
            self.assertGreaterEqual(lb.initial_seed(a, False), R**2 / T2 - 1)
            v, y = db.double_step(u, R * R / a["R4"][0])
            self.assertGreaterEqual(v, T2 * T2 / R2 - 1)
            B = db.certificate(m, q, x, a, bits=105)
            self.assertIsNotNone(B)
            self.assertLess(
                B["p"][0],
                (ln_bounds(G2 / (q * q * x) ** (8 * m * m), 110)[1]) / (8 * m * m),
            )
            self.assertGreater(B["M"][1], b["D4"][1])

    def test_field_and_doubling_intersection(self):
        for q, x in [(F(1, 2), F(1, 4)), (F(2, 3), F(99, 100)), (F(1, 5), F(1, 20))]:
            a = db.certificate(4, q, x, tr(4, q, x), 115)
            b = db.certificate(6, q, x, tr(6, q, x), 115)
            other = evaluate(6, q, x, tr(6, q, x), 115)
            for k in ("p", "M"):
                self.assertLess(
                    max(y[k][0] for y in (a, b, other)),
                    min(y[k][1] for y in (a, b, other)),
                )

    def test_zero_field_threshold(self):
        from projection_bounds import row_transfer, orbits

        for m, k in ((6, 93099), (7, 103913)):
            axial, diag, _ = row_transfer(m, F(1, 2), F(1))
            T = R = G = 0
            for s, mult in orbits(m):
                v = w = [int(i == s) for i in range(1 << m)]
                for i in range(1, 2 * m + 1):
                    v, w = axial(v), diag(w)
                    if i == m:
                        T += mult * v[s]
                R += mult * v[s]
                G += mult * w[s]
            ratio = F(2 * R**2 + 5 * G**2, 5 * T**4)
            self.assertTrue(F(k, 100000) < ratio < F(k + 1, 100000))

    def test_fallback_and_flip(self):
        q, x = F(1, 4), F(99, 100)
        self.assertIsNone(db.certificate(4, q, x))
        a, b = db.combined(4, q, x), db.combined(4, q, x, negative=True)
        self.assertFalse(a["certified_doubling"])
        self.assertEqual(a["p"], b["p"])
        self.assertEqual(a["M"], tuple(-z for z in reversed(b["M"])))
        self.assertIsNone(db.tail(F(1)))

    def test_weak_field(self):
        q, x = F(2, 3), F(99, 100)
        d = tr(6, q, x)
        a = evaluate(6, q, x, d, bits=120)
        b = db.combined(6, q, x, bits=120)
        self.assertTrue(b["certified_doubling"])
        for k, factor in (("p", 140000), ("M", 440000)):
            self.assertGreater(a[k][1] - a[k][0], factor * (b[k][1] - b[k][0]))


class TestLengths(unittest.TestCase):
    def test_plus_box_exact(self):
        for diag in (False, True):
            for d in (1, 2):
                q, x = F(3, 5), F(2, 3)
                val, cov = lb.upper_data(3, q, x, diag, depth=d, buffer=0, power=3)
                self.assertEqual(cov, exact_box(3, d, q, x, diag))
                self.assertGreater(val, 1)

    def test_bound_improves(self):
        q, x = F(2, 3), F(99, 100)
        for diag in (False, True):
            b = [
                lb.upper_data(5, q, x, diag, depth=d, buffer=4, power=d)[0]
                for d in range(7)
            ]
            self.assertTrue(all(u >= v for u, v in zip(b, b[1:])))
            c = [lb.rate_lower(6, tr(6, q, x), diag, rounds=d) for d in range(6)]
            self.assertEqual(c, sorted(c))

    def test_open_strip_with_buffer(self):
        q, x = F(4, 5), F(5, 7)
        for diag in (False, True):
            a = lb.upper_data(3, q, x, diag, depth=1, buffer=0)[1]
            b = lb.upper_data(3, q, x, diag, depth=1, buffer=1)[1]
            c = lb.upper_data(5, q, x, diag, depth=1, buffer=2)[1]
            self.assertTrue(a < b < c)

    def test_rates(self):
        for q, x in [(F(1, 2), F(1, 5)), (F(2, 3), F(99, 100)), (F(9, 10), F(99, 100))]:
            a = lb.enclose(4, q, x, w=5)
            b = lb.enclose(6, q, x, w=7)
            for k in ("axis", "diagonal"):
                self.assertTrue(0 < max(a[k][0], b[k][0]) < min(a[k][1], b[k][1]))
            self.assertLess(b["axis"][1], b["diagonal"][0])
            self.assertLess(b["diagonal"][1], 2 * b["axis"][1])


if __name__ == "__main__":
    unittest.main()
