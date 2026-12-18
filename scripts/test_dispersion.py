"""Local chain calculation and orbit normalization for axial pair dispersion."""

import unittest
from sympy import symbols, expand, Poly
from check_dispersion import orbits

X, Y, z, n = symbols("X Y z n")
alpha = Y * (1 - Y)
beta = Y * (1 - Y) ** 2


def trunc(a, d=4):
    return sum(c * X**i for (i,), c in Poly(a, X).terms() if i <= d)


def inv(a):
    assert a.subs(X, 0) == 1
    out = 1
    for i in range(4):
        out = trunc(1 + (1 - a) * out)
    return out


class Tests(unittest.TestCase):
    def test_chain(self):
        L = 1 + Y**2 * X + Y**2 * alpha * X**2 + Y**2 * alpha * (alpha - Y**2) * X**3
        self.assertEqual(expand(trunc(L**2 - (1 + Y * X) * L + alpha * X, 3)), 0)
        t = trunc(alpha * X * inv(L**2))
        a = trunc(Y * X * inv(L))
        u = trunc((L - 1) * inv(2 * L - 1 - Y * X))
        V = trunc(u * a * (1 - u * a) - 2 * u * (1 - u) * a**2 * inv(1 + t))
        self.assertEqual(
            expand(
                V
                - Y**3
                * X**2
                * (1 - 4 * Y**2 * X + Y**2 * (15 * Y**2 - 6 * Y + 1) * X**2)
            ),
            0,
        )

    def test_three_contributions(self):
        Z = (1 - Y) / Y
        W = 2 + 2 * z
        chain = Y**2 * (15 * Y**2 - 6 * Y + 1)
        metric = -Z * Y**2 * W
        separated = beta * alpha**2 / (beta - alpha**2) * W
        triples = Z * (Y**2 * W + (n - 4) * Y**4)
        ground = -n * Z * Y**4
        wanted = Y**2 * (19 * Y**2 - 12 * Y + 3 + 2 * (1 - Y) * z)
        self.assertEqual(
            (chain + metric + separated + triples + ground - wanted).cancel(), 0
        )

    def test_pair_orbits(self):
        for n in range(6, 13):
            pairs = [o for o in orbits(n) if o[0].bit_count() == 2]
            self.assertEqual(sum(map(len, pairs)), n * (n - 1) // 2)
            self.assertEqual(sum(len(o) < n for o in pairs), int(n % 2 == 0))
            for h in range(n):
                active = [o for o in pairs if len(o) * h % n == 0]
                self.assertEqual(sum(3 in o for o in active), 1)


if __name__ == "__main__":
    unittest.main()
