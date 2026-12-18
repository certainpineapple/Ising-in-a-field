"""Independent checks of the diagonal moment construction."""

import unittest
from fractions import Fraction as F
from joint_moments import (
    torus,
    build,
    trial,
    certificate,
    enclose,
    form,
    primitive,
    solve,
    matvec,
    active,
)
from filter_bounds import rectangle
from helical_bounds import reference


def long_rows(n, a, b, Y, X):
    """Propagate a+b times on the *long* n-bit space with the screw closing."""
    N = 1 << n

    def shift(x):
        return (x >> 1) | ((x & 1) << (n - 1))

    def step(x, y):
        broken = (x ^ y).bit_count() + (shift(x) ^ y).bit_count()
        assert not broken % 2
        return X ** y.bit_count() * Y ** (broken // 2)

    T = [[step(i, j) for j in range(N)] for i in range(N)]
    M = [[F(i == j) for j in range(N)] for i in range(N)]
    for _ in range(a + b):
        M = [[sum(u * v for u, v in zip(row, col)) for col in zip(*T)] for row in M]
    Z = mark = F(0)
    for i, row in enumerate(M):
        j = i
        for _ in range(b):
            j = shift(j)
        Z += row[j]
        mark += row[j] * (n - 2 * i.bit_count())
    return Z, mark / n


def enumerate_graph(n, a, b, Y, X):
    """Independent quotient construction in the original square lattice."""
    t = a + b
    N = n * t

    def index(x, y):
        j, i = divmod(x + y, t)
        return i * n + (y - j * b) % n

    edges = [
        (index(i - j, j), k)
        for i in range(t)
        for j in range(n)
        for k in (index(i - j + 1, j), index(i - j, j + 1))
    ]
    z = mag = F(0)
    for word in range(1 << N):
        broken = sum(((word >> i) ^ (word >> j)) & 1 for i, j in edges)
        assert not broken % 2
        w = X ** word.bit_count() * Y ** (broken // 2)
        z += w
        mag += w * (N - 2 * word.bit_count())
    return z, mag / N


class TestJoint(unittest.TestCase):
    Y = F(1, 4)
    X = F(1, 12)

    def test_quotient_and_loops(self):
        for a, b in ((1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (2, 2)):
            self.assertEqual(
                torus(3, a, b, F(2, 5), F(4, 9)),
                enumerate_graph(3, a, b, F(2, 5), F(4, 9)),
            )

    def test_long_short_duality(self):
        for n, a, b in (
            (3, 0, 0),
            (3, 4, 2),
            (3, 6, 3),
            (3, 6, 4),
            (3, 6, 2),
            (4, 3, 2),
            (3, 4, 0),
            (3, 5, 3),
            (4, 4, 2),
            (4, 1, 3),
            (4, 3, 3),
        ):
            for y in (self.Y, F(2, 5)):
                data = torus(n, a, b, y, self.X)
                self.assertEqual(data, long_rows(n, a, b, y, self.X))
                self.assertEqual(data, torus(n, b, a, y, self.X))

    def test_reduced_diagonal(self):
        for a, n in ((3, 8), (4, 7), (5, 11)):
            Z, M = rectangle(a, n, F(1, 2), self.X)
            self.assertEqual(torus(n, a, a, self.Y, self.X), (Z, Z * M))

    def test_degenerate_quotient(self):
        self.assertEqual(active([[F(1), F(2)], [F(2), F(4)]]), [0])
        A = [[F(3), F(1)], [F(1), F(2)]]
        w = solve(A, [F(2), F(0)])
        self.assertEqual(primitive(matvec(A, w)), [1, 0])
        with self.assertRaises(ArithmeticError):
            active([[0, 1], [1, 0]])

    def test_constant_trial(self):
        n, m = 11, 5
        Z = torus(n, m - 2, m - 2, self.Y, self.X)[0]
        Zp = torus(n, m - 1, m - 1, self.Y, self.X)[0]
        z = certificate(m, n, self.Y, self.X, 128, 0)
        self.assertEqual(z["S"], Zp / Z)

    def test_compression(self):
        n, m = 12, 6
        data = build(n, m, self.Y, self.X)
        _, A, B, C, O = data
        coeff, q = trial(A, B, 2)
        self.assertEqual(q, 6)
        self.assertGreater(form(A, coeff), 0)
        self.assertGreaterEqual(form(C, coeff) * form(A, coeff), form(B, coeff) ** 2)
        self.assertLessEqual(abs(form(O, coeff)), form(A, coeff))
        with self.assertRaises(ArithmeticError):
            enclose(n, m, self.Y, self.X, data, [0] * q)
        p = enclose(n, m, self.Y, self.X, data, coeff)
        flipped = enclose(n, m, self.Y, self.X, data, coeff, negative=True)
        self.assertEqual(p["p"], flipped["p"])
        self.assertEqual(flipped["M"], tuple(-x for x in p["M"][::-1]))

    def test_plane_comparison(self):
        for m, n, Y, X in ((5, 14, self.Y, self.X), (5, 14, F(9, 25), F(1, 3))):
            z = certificate(m, n, Y, X, 128)
            p, M = reference(Y, X, 7, 136)
            for k, a in (("p", p), ("M", M)):
                l, h = z[k]
                self.assertLessEqual(max(a.l, l), min(a.h, h))

    def test_information_gain(self):
        full = certificate(6, 18, self.Y, self.X, 160)
        radial = certificate(6, 18, self.Y, self.X, 160, radial=True)
        for k in ("p", "M"):
            self.assertLess(
                (full[k][1] - full[k][0]) * 10**7, radial[k][1] - radial[k][0]
            )
        self.assertLess(full["p"][1] - full["p"][0], F(64, 10**23))

    def test_refusal(self):
        with self.assertRaises(ValueError):
            certificate(2, 4, self.Y, self.X)
        with self.assertRaises(ValueError):
            torus(4, 2, -1, self.Y, self.X)
        with self.assertRaises(ArithmeticError):
            certificate(3, 24, F(1, 2), F(99, 100))


if __name__ == "__main__":
    unittest.main()
