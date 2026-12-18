"""Tests for the two-trace, one-variable criterion."""

from fractions import Fraction as F
from functools import lru_cache
import unittest
from five_tori import traces, evaluate
import pair_bounds as pb
from length_bounds import rate_upper


@lru_cache(None)
def raw(m, q, x):
    return traces(m, q, x)


class TestPair(unittest.TestCase):
    def test_root(self):
        self.assertTrue(pb.admissible(F(29945578, 10**8)))
        self.assertFalse(pb.admissible(F(29945579, 10**8)))
        self.assertFalse(pb.admissible(F(3, 10)))
        self.assertFalse(pb.admissible(F(1)))
        self.assertFalse(pb.admissible(F(0)))

    def test_majorant(self):
        cur = 0
        for j in range(1, 300):
            x = F(j, 1000)
            c = pb.majorant(x)
            self.assertGreater(c, cur)
            self.assertLess(c * x, 1)
            cur = c
            for y in (x, x / 2, x / 3, x / 4):
                self.assertLessEqual(pb.advance(y), c * y * y)
                self.assertGreaterEqual(
                    pb.four_lower(y) * (1 - c * pb.advance(y)), 1 - c * y
                )

    def test_integer_steps(self):
        for q, x in (
            (F(1, 2), F(99, 100)),
            (F(2, 3), F(99, 100)),
            (F(1, 4), F(1, 3)),
            (F(1, 2), F(1, 50)),
        ):
            for diag in (False, True):
                m = 3
                (T, mt), (R, mr) = pb.trace_pair(m, q, x, diag)
                (C, mc), (E, me) = pb.trace_pair(2 * m, q, x, diag)
                a = 1 - R * R / T**4
                self.assertGreaterEqual(C, pb.four_lower(a) * T**4)
                self.assertGreaterEqual(C * mc, 2 * R**2 * mr - T**4 * mt)
                if not pb.admissible(a):
                    continue
                self.assertLessEqual(1 - E * E / C**4, pb.advance(a))
                r = pb.evaluate_pair(m, q, x, ((T, mt), (R, mr)), diag)
                self.assertLessEqual(mc, r["cover_cap"])
                self.assertLessEqual(me, r["M"][1])
                self.assertLess(r["length_lower"], rate_upper(5, q, x, diag))

    def test_gauge(self):
        q, x = F(1, 2), F(1, 3)
        d = raw(4, q, x)
        for diag, k, j in ((False, "R1", "R2"), (True, "D2", "D4")):
            self.assertEqual(pb.trace_pair(4, q, x, diag), (d[k], d[j]))
            a = pb.certificate(4, q, x, diag)
            b = pb.certificate(4, q, x, diag, negative=True)
            self.assertEqual(a["p"], b["p"])
            self.assertEqual(a["M"], tuple(-z for z in reversed(b["M"])))

    def test_full_projection_needed_for_example(self):
        q, x = F(1, 2), F(99, 100)
        a = pb.certificate(4, q, x)
        u = a["x"]
        old = u / (1 - 2 * u)
        self.assertGreater(old**2 * (1 - old**2 / 4), u)
        self.assertLess(pb.advance(u), u)
        self.assertTrue(F(2759, 10000) < u < F(2760, 10000))
        self.assertIsNone(pb.certificate(3, q, x))
        self.assertTrue(pb.certificate(4, q, F(1)))
        self.assertIsNone(pb.certificate(4, q, F(1), diag=False))

    def test_successive_enclosures(self):
        for q, x in ((F(2, 3), F(99, 100)), (F(1, 2), F(1, 5)), (F(1, 2), F(99, 100))):
            a, b = (pb.certificate(m, q, x, bits=118) for m in (4, 6))
            other = evaluate(6, q, x, raw(6, q, x), 118)
            for k in ("p", "M"):
                self.assertLess(
                    max(A[k][0] for A in (a, b, other)),
                    min(A[k][1] for A in (a, b, other)),
                )

    def test_magnetic_refinement(self):
        a = pb.certificate(6, F(1, 2), F(1, 50))
        l, h = a["M"]
        self.assertGreater(l * (a["factor"] - 1), 3 * (h - l))

    def test_rounded_iterates(self):
        q, x = F(1, 2), F(99, 100)
        d = pb.trace_pair(4, q, x)
        a = pb.evaluate_pair(4, q, x, d, bits=22)
        b = pb.evaluate_pair(4, q, x, d, bits=128)
        self.assertLessEqual(a["p"][0], b["p"][0])
        self.assertGreaterEqual(a["p"][1], b["p"][1])
        self.assertGreaterEqual(a["M"][1], b["M"][1])
        self.assertLessEqual(a["length_lower"], b["length_lower"])


if __name__ == "__main__":
    unittest.main()
