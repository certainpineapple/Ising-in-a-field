"""Direct orbit calculation of the leading one- and two-site matrix over finite fields."""

import unittest
from itertools import combinations
from fractions import Fraction
from pressure_hankel import enclosures


class PairTransfer(unittest.TestCase):
    def test_shift_and_elimination(self):
        # Primitive roots in small test fields.  eta is either square root
        # of the inverse translation eigenvalue.
        for n, p in [(7, 113), (9, 181), (11, 199), (13, 157)]:
            self.check_field(n, p)

    def check_field(self, n, p):
        N = (n - 1) // 2
        single = [(j,) for j in range(n)]
        pair = list(combinations(range(n), 2))
        labels = single + pair
        Y = pow(4, -1, p)
        c = 3
        a = pow(Y * (1 - Y), 2, p)
        alpha = Y * (1 - Y) % p
        etas = [e for e in range(1, p) if pow(e, 2 * n, p) == 1]
        self.assertEqual(len(etas), 2 * n)
        # Expand the product over the incident old sites in the Boolean
        # monomial basis. All coefficients, including shared sites, are retained.
        cols = {}
        for inp in labels:
            v = {(): pow(Y, 2 * len(inp), p)}
            for j in inp:
                for i in [j, (j + 1) % n]:
                    nxt = dict(v)
                    for key, x in v.items():
                        index = tuple(sorted(set(key) | {i}))
                        nxt[index] = (nxt.get(index, 0) + c * x) % p
                    v = nxt
            cols[inp] = v
        for eta in etas:
            s = (eta + pow(eta, -1, p)) % p
            w = c * (s - pow(s, -1, p)) % p
            sign = pow(eta, n, p)

            def apply(d):
                v = {}
                for i in range(n):
                    j = (i + d) % n
                    inp = tuple(sorted({i, j}))
                    phase = pow(eta, -2 * i - d - 1, p)
                    for key, x in cols[inp].items():
                        v[key] = (v.get(key, 0) + x * phase) % p
                return v

            first = apply(0)
            self.assertEqual(first[0,], alpha * s % p)
            for d in range(1, N + 1):
                v = apply(d)
                z = v[0,] * pow(first[0,], -1, p) % p
                for i in range(1, N + 1):
                    actual = (
                        (v.get((0, i), 0) - z * first.get((0, i), 0))
                        * pow(eta, i, p)
                        % p
                    )
                    expected = (
                        a
                        * (
                            (abs(i - d) == 1)
                            + (i == d) * s
                            + (i == d == 1) * w
                            + (i == d == N) * sign
                        )
                        % p
                    )
                    self.assertEqual(actual, expected, (n, p, eta, i, d))

    def test_hankel_enclosure(self):
        a = enclosures(1, Fraction(1, 4), Fraction(1, 12), bits=84)
        self.assertLess(a["cert"]["p"].h - a["cert"]["p"].l, Fraction(132, 10**8))
        self.assertLess(a["both"]["p"].h, a["late2"]["p"].l)
        self.assertGreater(a["both"]["M"].l, a["late2"]["M"].h)


if __name__ == "__main__":
    unittest.main()
