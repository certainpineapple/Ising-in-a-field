"""Regression checks for the local recurrence, evolution and random bonds."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
import unittest
import defect_evolution as de
import local_growth as lg
import local_table as lt
from bernstein_law import from_inverse, load_table
from intervals import ln_bounds
from pressure_inverse import add, evalpoly
from pressure_correlation import quotient


@lru_cache(None)
def grouped(params):
    """Three-spin triangle, partition and F_0 numerator as polynomials in x."""
    edges = ((0, 1), (1, 2), (2, 0))
    Z = [Q(0)] * 3
    R = [Q(0)] * 3
    for bits in product((0, 1), repeat=3):
        odds = set()
        a = Q(1)
        for p, e, active in zip(params, edges, bits):
            a *= p / 2 if active else (1 - p / 2)
            if active:
                odds.symmetric_difference_update(e)
        Z[len(odds) // 2] += a
        odds.symmetric_difference_update({0})
        R[(len(odds) - 1) // 2] += a

    def convert(v):
        return tuple(
            sum(a * (-1) ** j * comb(i, j) for i, a in enumerate(v))
            for j in range(len(v))
        )

    return convert(Z), convert(R)


def averaged(k, s, x, order=10):
    rows = [
        [(si, Q(1))]
        if not k
        else [(Q(j, k), comb(k, j) * si**j * (1 - si) ** (k - j)) for j in range(k + 1)]
        for si in s
    ]
    avg = [Q(0)] * (order + 1)
    mid = lower = upper = Q(0)
    for sample in product(*rows):
        z, r = grouped(tuple(a for a, b in sample))
        prob = prod(b for a, b in sample)
        avg = add(avg, quotient(r + (Q(0),) * (order + 1 - len(r)), z), prob)
        mid += prob * evalpoly(r, x) / evalpoly(z, x)
        l, h = ln_bounds(evalpoly(z, x))
        lower -= prob * h / 3
        upper -= prob * l / 3
    return avg, mid, lower, upper


def effective(s, k, x):
    den = sum(
        comb(k, j) * s**j * (1 - s) ** (k - j) / (2 - x * Q(j, k)) for j in range(k + 1)
    )
    return (2 - 1 / den) / x


class LocalGrowthTests(unittest.TestCase):
    def test_disconnected(self):
        A = frozenset(e for _, e in lg.adjacent(lg.O))
        self.assertEqual(lg.Growth(Q(2, 5)).F(4, A=A), (1, 0, 0, 0, 0))

    def test_internal_parity(self):
        M = lg.Growth(Q(1, 3))
        self.assertEqual(M.weight(1, (), 4, 0), Q(1, 81))
        self.assertEqual(M.weight(2, ((0, 1),), 0, 0), Q(1, 9))
        self.assertEqual(M.weight(2, ((0, 1),), 0, 1), Q(1, 3))

    def test_uniform_endpoints(self):
        self.assertEqual(lg.Growth(1).F(4), (1, 0, 0, 0, 0))
        self.assertEqual(
            lg.Growth(0).F(4), tuple(Q(comb(2 * n, n), 4**n) for n in range(5))
        )

    def test_locality(self):
        A = frozenset(
            [
                lg.edge((2, 1), (2, 2)),
                lg.edge((0, 0), (-1, 0)),
                lg.edge((0, 1), (0, 2)),
                lg.edge((0, 2), (-1, 2)),
            ]
        )
        a = lg.Growth(Q(1, 4))
        b = lg.Growth(Q(1, 4), False)
        self.assertEqual(a.F(4, A=A), b.F(4, A=A))
        self.assertEqual(a.L(4, A=A), b.L(4, A=A))

    def test_infinite_lattice(self):
        for q in [Q(1, 5), Q(2, 5), Q(9, 10)]:
            f, l, _ = lg.compare(q, 4)
            self.assertEqual(f[1], (1 - q**4) / 2)
            self.assertEqual(l[1], q**4)

    def test_joint_table(self):
        rows = lt.recover(4)
        self.assertEqual(rows, from_inverse(load_table()[:5]))

    def test_field_equations(self):
        self.assertEqual(de.examples(), 104)

    def test_change_of_time(self):
        for q in [Q(1, 4), Q(2, 5), Q(4, 5)]:
            M, L, _ = de.check_plane(q, 4)
            self.assertEqual(M[1], -(q**4))
            self.assertEqual(L[1], 2 * q**4)

    def test_different_recursions(self):
        # Broken edge in an anisotropic local environment.
        A = frozenset(
            [
                lg.edge(lg.O, lg.E),
                lg.edge((1, 0), (1, 1)),
                lg.edge((2, 0), (3, 0)),
                lg.edge((0, 0), (-1, 0)),
            ]
        )
        q = Q(3, 7)
        U, V = lg.Growth(q), de.Evolution(q)
        self.assertEqual(de.change(U.F(4, A=A), True), V.magnetization(4, A=A))
        self.assertEqual(de.change(U.L(4, A=A), False), V.L(4, A=A))

    def test_bounds(self):
        self.assertEqual(de.bounds(1, 1, 1), (0, 0))
        a, b = de.bounds(Q(99, 100), 12, 9)
        self.assertLess(a, Q(25, 10**12))
        self.assertEqual(b, a * Q(100, 199))

    def test_random_replacement(self):
        for x in (Q(1, 3), Q(63, 64)):
            for s in ((Q(1, 4), Q(3, 4), Q(2, 3)), (Q(2, 5),) * 3):
                pure = averaged(0, s, x)
                high = averaged(1, s, x)
                for k in (2, 3):
                    mid = averaged(k, s, x)
                    cap = tuple(effective(v, k, x) for v in s)
                    upper = averaged(0, cap, x)
                    for a, b, c in zip(pure[0], mid[0], high[0]):
                        self.assertTrue(a <= b <= c)
                    self.assertTrue(pure[1] <= mid[1] <= upper[1])
                    for c, v in zip(cap, s):
                        self.assertTrue(v <= c <= v + x / (2 - x) * v * (1 - v) / k)
                    # Triangle has one edge per site.
                    err = (x / (2 - x)) ** 2 * sum(v * (1 - v) for v in s) / (6 * k)
                    self.assertLess(mid[3] - pure[2], err)
                    self.assertGreater(mid[2], pure[3])
                    high = mid

    def test_critical_coordinate(self):
        for n in range(1, 500):
            j = 8 * n - lt.critical_index(n)
            self.assertTrue((j - 1) ** 2 < 32 * n * n < j**2)

    def test_triangle_obstruction(self):
        # A failed guess: L_01+L_13-L_03 need not be coefficientwise positive.
        from replica_coefficients import CheckGraph
        from test_response_laws import normalize

        G = CheckGraph(5, [(0, 1, "2/5"), (0, 2, "1/10"), (3, 4, "3/10")])
        P = normalize(G.zz(G.V), 0)

        def L(i, j):
            num = normalize(G.zz(G.V, (i, j)), 0)
            return quotient(add(P, num, -1) + [0] * 7, P)

        defect = add(add(L(0, 1), L(1, 3)), L(0, 3), -1)
        self.assertTrue(min(defect[:6]) >= 0)
        self.assertEqual(defect[6], Q(-2132862741, 1600000000000))


if __name__ == "__main__":
    unittest.main()
