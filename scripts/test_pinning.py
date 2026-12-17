"""Finite checks for plus domains, complex shifts and the cumulant expansion."""

from collections import defaultdict
from fractions import Fraction as F
from math import factorial
import unittest
from pressure_inverse import times


def subsets(S):
    A = S
    while True:
        yield A
        if A == 0:
            return
        A = (A - 1) & S


def box(l, h):
    edges = []
    for y in range(h):
        for x in range(l):
            i = x + y * l
            if x + 1 < l:
                edges.append((i, i + 1))
            if y + 1 < h:
                edges.append((i, i + l))
    n = l * h

    def perimeter(s):
        return 4 * s.bit_count() - 2 * sum(((s >> a) & (s >> b) & 1) for a, b in edges)

    return n, [perimeter(s) for s in range(1 << n)]


def means(n, b, q):
    return [(n - 2 * s.bit_count(), q ** b[s]) for s in range(1 << n)]


def multiply(a, b, k):
    return times(a, b)[: k + 1]


def quotient(p, q, k):
    y = []
    for j in range(k + 1):
        y.append((p[j] - sum(q[i] * y[j - i] for i in range(1, j + 1))) / q[0])
    return y


class Pinning(unittest.TestCase):
    def test_pin_numerator(self):
        # Include every nested pair of induced plus domains in the rectangle.
        n, per = box(3, 2)
        for q in (F(1, 4), F(3, 5)):
            # A common denominator for products of two spin weights.
            den = 2 * max(per)
            w = [q.numerator**i * q.denominator ** (den - i) for i in range(den + 1)]
            total = 0
            positive = 0
            for A in range(1, 1 << n):
                for B in subsets(A):
                    for i in range(n):
                        if not (B >> i) & 1:
                            continue
                        total += 1
                        p = defaultdict(int)
                        for S in subsets(B):
                            for T in subsets(A):
                                # union and intersection encode the exponents 0,1,2
                                sign = ((T >> i) & 1) - ((S >> i) & 1)
                                p[S | T, S & T] += sign * w[per[S] + per[T]]
                        self.assertGreaterEqual(min(p.values()), 0)
                        positive += int(max(p.values()) > 0)
            self.assertEqual(total, n * 3 ** (n - 1))
            self.assertGreater(positive, 0)

    def test_pinned_site(self):
        n, per = box(2, 2)
        for q in (F(1, 4), F(3, 5)):
            flux = (F(1), F(1, 2), F(1, 3), F(1, 4))
            weights = [q**b for b in per]
            for s in range(1 << n):
                for i in range(n):
                    if s >> i & 1:
                        weights[s] *= flux[i]

            def mean(A, mask):
                return sum(
                    weights[s] * (-1) ** ((s & mask).bit_count()) for s in subsets(A)
                ) / sum(weights[s] for s in subsets(A))

            for A in range(1, 1 << n):
                for i in range(n):
                    for j in range(n):
                        r, b = 1 << i, 1 << j
                        if i == j or not A & r or not A & b:
                            continue
                        m, g = mean(A, r), mean(A, b)
                        d = mean(A ^ b, r) - m
                        self.assertEqual(d * (1 + g), mean(A, r | b) - m * g)
                        self.assertGreaterEqual(d, 0)

    def test_spin_flip(self):
        for L in (1, 2, 3):
            n, per = box(L, L)
            for s in range(1 << n):
                self.assertLessEqual(abs(per[s] - per[s ^ ((1 << n) - 1)]), 4 * L)
            self.assertEqual(per[-1], 4 * L)

    def test_centered_series(self):
        k = 10
        for L in (1, 2, 3):
            n, b = box(L, L)
            for q in (F(1, 4), F(1, 2)):
                raw = means(n, b, q)
                z = sum(w for s, w in raw)
                avg = sum(w * s for s, w in raw) / z
                vals = [(s, (s - avg) / L, w / z) for s, w in raw]
                g = [
                    sum(w * y**j for _, y, w in vals) / factorial(j)
                    for j in range(k + 1)
                ]
                self.assertEqual(g[0], 1)
                self.assertEqual(g[1], 0)
                # Log coefficients obtained by formal division of G' by G.
                der = [i * a for i, a in enumerate(g) if i]
                h = quotient(der, g, k - 1)
                cumul = [F(0)] + [v / (j + 1) for j, v in enumerate(h)]
                self.assertEqual(
                    2 * cumul[2], sum(w * (s - avg) ** 2 for s, y, w in vals) / L**2
                )
                # Compare exponential and marked-site Taylor products degree by degree.
                exponential = [F(1)] + [F(0)] * k
                term = exponential[:]
                for j in range(1, k + 1):
                    term = [F(a, j) for a in multiply(term, cumul, k)]
                    exponential = [a + c for a, c in zip(exponential, term)]
                self.assertTrue(all(isinstance(x, F) for x in exponential))
                self.assertEqual(exponential, g)
                for i in range(n):
                    signs = [1 - 2 * ((s >> i) & 1) for s in range(1 << n)]
                    numerator = [
                        sum(sign * w * y**j for sign, (_, y, w) in zip(signs, vals))
                        / factorial(j)
                        for j in range(k + 1)
                    ]
                    standard = [
                        [
                            sum(
                                w * sign * (s / F(L)) ** j
                                for sign, (s, y, w) in zip(mult, vals)
                            )
                            / factorial(j)
                            for j in range(k + 1)
                        ]
                        for mult in (signs, [1] * len(signs))
                    ]
                    site = quotient(*standard, k)
                    self.assertEqual(multiply(exponential, site, k), numerator)


if __name__ == "__main__":
    unittest.main()
