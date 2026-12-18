"""Independent finite checks for the common-length and Chebyshev estimates. All assertions use integers or fractions."""

import unittest
from itertools import product
from math import comb
from fractions import Fraction as F
from filter_bounds import (
    rectangle,
    coefficients,
    upper_root,
    certificate,
    layout,
    adjacent_plan,
)
from pair_bounds import certificate as pair, trace_pair
from pole_series import weights, bounds

q = F(1, 2)
X = F(1, 3)


def dense(l, n, q, X, diag):
    """Build an entire step without rotations of terminal indices or orbit reduction."""
    states = range(1 << l)

    def rot(x):
        return (x >> 1) | ((x & 1) << (l - 1))

    field = [X ** i.bit_count() for i in states]
    if diag:
        links = [
            [q ** ((x ^ y).bit_count() + (rot(x) ^ y).bit_count()) for y in states]
            for x in states
        ]
        T = [
            [
                field[j] * sum(links[i][z] * links[j][z] * field[z] for z in states)
                for j in states
            ]
            for i in states
        ]
    else:
        T = [
            [
                field[j] * q ** ((j ^ rot(j)).bit_count() + (i ^ j).bit_count())
                for j in states
            ]
            for i in states
        ]
    A = T
    for _ in range(1, n):
        A = [[sum(x * y for x, y in zip(row, col)) for col in zip(*T)] for row in A]
    Z = sum(A[i][i] for i in states)
    return Z, sum(A[i][i] * (1 - 2 * (i & 1)) for i in states) / Z


def overlap(tc, a, b):
    for name in ("p", "M"):
        left = max(a[name][0], b[name][0])
        right = min(a[name][1], b[name][1])
        tc.assertLessEqual(left, right, name)


class Filters(unittest.TestCase):
    def test_dense_nonmultiple(self):
        for diag in (False, True):
            for l, n in ((3, 4), (3, 5), (4, 5)):
                self.assertEqual(rectangle(l, n, q, X, diag), dense(l, n, q, X, diag))

    def test_swap_axes_and_two_traces(self):
        for diag in (False, True):
            self.assertEqual(rectangle(4, 5, q, X, diag), rectangle(5, 4, q, X, diag))
            self.assertEqual(
                tuple(rectangle(4, n, q, X, diag) for n in (4, 8)),
                trace_pair(4, q, X, diag),
            )

    def test_chebyshev_closed_coefficients(self):
        for d, r in product(range(1, 17), (F(1, 3), F(1, 16), F(5, 6))):
            cs = coefficients(d, r)
            ts = [
                (-1) ** (d - j) * F(d, d + j) * comb(d + j, 2 * j) * (4 / r) ** j
                for j in range(d + 1)
            ]
            self.assertEqual(cs, ts)
            for i in range(11):
                val = sum(c * (r * i / 10) ** j for j, c in enumerate(cs))
                self.assertLessEqual(abs(val), 1)

    def test_upper_roots(self):
        for m, z in product(
            (3, 8, 19), (F(1, 123**100), F(17, 18), F(1, 3), F(999, 1000))
        ):
            hi = upper_root(z, m, 23)
            self.assertTrue(hi**m >= z >= (hi / (1 + F(1, 2**23))) ** m)

    def test_tensor_products_and_mark(self):
        rs = [F(0), F(1, 24), F(1, 5), F(7, 16)]
        marks = [F(1), F(-2), F(2, 5), F(3, 2)]
        L = 3
        h = sum(x**L for x in rs)
        cs = coefficients(3, F(1, 2))
        for k in range(1, 5):
            trace = integral = mark = F(0)
            for I in product(range(len(rs)), repeat=k):
                y = F(1)
                for i in I:
                    y *= rs[i]
                trace += y**L
                integral += sum(c * y ** (L + j) / (L + j) for j, c in enumerate(cs))
                mark += marks[I[0]] * sum(c * y ** (L + j) for j, c in enumerate(cs))
            self.assertEqual(trace, h**k)
            self.assertLessEqual(abs(integral), h**k / L)
            self.assertLessEqual(abs(mark), 2 * h**k)

    def test_adjacent_inequality(self):
        ratios = [F(1, 2), F(1, 4), F(1, 7)]
        for l in range(3, 13):
            a, b = (sum(x**k for x in ratios) for k in (l, l + 1))
            ratio = (1 + a) ** (l + 1) / (1 + b) ** l - 1
            self.assertGreaterEqual(ratio, a * (1 + l * (1 - max(ratios))))

    def test_adaptive_ordinary_diagonal_and_negative(self):
        x = F(1, 12)
        ref = pair(5, q, x, bits=100)
        for diag in (True, False):
            a = certificate(5, q, x, diag)
            b = certificate(5, q, x, diag, negative=True)
            self.assertEqual(a["p"], b["p"])
            lo, hi = a["M"]
            self.assertEqual(b["M"], (-hi, -lo))
            overlap(self, a, ref)

    def test_bare_and_adjacent(self):
        for diag in (True, False):
            x = F(1, 8)
            a = certificate(5, q, x, diag, bootstrap=False)
            b = certificate(5, q, x, diag, adjacent=True)
            c = pair(5, q, x, bits=100)
            overlap(self, a, b)
            overlap(self, c, b)
            self.assertTrue(x ** (b["n"] * b["nu"]) <= (b["r"] / 4) ** 5)
            self.assertIsNone(b["y"])

    def test_adjacent_sample(self):
        a = certificate(6, q, F(1, 12), adjacent=True, bits=156)
        self.assertEqual((a["L"], a["n"]), (3, 12))
        self.assertLess(a["p"][1] - a["p"][0], F("8.37e-21"))
        self.assertLess(a["M"][1] - a["M"][0], F("1.21e-18"))
        overlap(self, a, pair(6, q, F(1, 12), bits=150))

    def test_series_telescope(self):
        for N, w in product(range(1, 10), (F(1, 11), F(1, 2), F(2, 3))):
            r, cs = weights(N, w)
            A = 2 / r - 1
            self.assertEqual(2 * A * w, 1 + w * w)
            data = [F(i + 5, i * i + 3) for i in range(N + 1)]
            B = [
                sum(t * y for t, y in zip(coefficients(d, r), data))
                for d in range(N + 1)
            ]
            C = [
                b - (2 * A * B[d - 1] if d else 0) + (B[d - 2] if d >= 2 else 0)
                for d, b in enumerate(B)
            ]
            self.assertEqual(
                sum(c * y for c, y in zip(cs, data)),
                2 * sum(c * w**d for d, c in enumerate(C)) / (1 - w * w),
            )

    def test_series_mixed_and_short(self):
        for x, expected in ((X, 0), (F(3, 5), 3), (F(4, 5), 4)):
            a = bounds(3, q, x)
            self.assertEqual(a["k"], expected)
            b = pair(5, q, x)
            self.assertIsNotNone(b)
            overlap(self, a, b)

    def test_series_precise(self):
        a = bounds(3, q, F(1, 12))
        b = certificate(6, q, F(1, 12))
        overlap(self, a, b)
        for name in ("p", "M"):
            lo, hi = a["S" + name]
            self.assertLess(hi - lo, F(1, 10**30))
            self.assertLess(a["tail" + name], F(1, 10**11))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            layout(3, q, F(99, 100))
        with self.assertRaises(ValueError):
            adjacent_plan(3, q, X)
        with self.assertRaises(ValueError):
            bounds(3, q, X, w=F(1, 1000))
        with self.assertRaises(ValueError):
            rectangle(4, 3, q, F(1))


if __name__ == "__main__":
    unittest.main()
