"""Exact tests of the sampling, covariance and torus formulas."""

import unittest
from math import comb
from fractions import Fraction as F

import bernstein_law as bl
import pressure_correlation as pc
import replica_coefficients as rc
import torus_error as te
from pressure_inverse import series_table, load_table, add, times
from matching_moments import moments, check_trig


def normalize(P, factor):
    # Reconstruct P_G and F_i P_G from direct spin sums, cancelling
    # (1+X)^N and optionally (1-X)/(1+X).
    N = len(P) - 1
    R = list(P)
    out = []
    for k in range((N - factor) // 2 + 1):
        b = N - factor - 2 * k
        c = [comb(b, j) for j in range(b + 1)]
        if factor:
            c = times(c, [1, -1])
        out.append(F(R[k], 4**k))
        R = add(R, [0] * k + c, -R[k])
    if any(R):
        raise ArithmeticError("nonzero remainder")
    return out


def check_cover(N, edges, flip, g, limit=30):
    E = [(a, b, F(q)) for a, b, q in edges]
    G = rc.CheckGraph(N, E)
    H = rc.CheckGraph(
        2 * N,
        [
            (2 * a + i, 2 * b + (i ^ (j in flip)), q)
            for j, (a, b, q) in enumerate(E)
            for i in (0, 1)
        ],
    )
    P = normalize(G.zz(G.V), 0)
    Z = normalize(H.zz(H.V), 0)
    Q = pc.quotient(times(P, P) + [0] * (limit + 1), Z)[: limit + 1]
    if Q[0] != 1 or min(Q) < 0 or any(Q[1:g]) or not Q[g]:
        raise ArithmeticError(("ratio", Q))
    for a in G.V:

        def rooted(graph, v, p):
            num = normalize(graph.zz(graph.V, (v,)), 1)
            return pc.quotient(num + [0] * (limit + 1), p)[: limit + 1]

        D = add(rooted(H, 2 * a, Z), rooted(G, a, P), -1)
        if min(D) < 0 or any(D[:g]):
            raise ArithmeticError(("root", a, D))
    return Q[g]


class ResponseLaws(unittest.TestCase):
    def test_replica(self):
        self.assertEqual(rc.examples(), 144)

    def test_multivariate(self):
        self.assertEqual(
            rc.multivariate(3, [(0, 1), (1, 2), (0, 2)], 4), [104, 111, 86, 257]
        )
        self.assertEqual(
            rc.multivariate(4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3),
            [221, 158, 179, 692],
        )

    def test_Lagrange(self):
        rows = bl.from_pressure(series_table()[:11])
        self.assertEqual(rows, bl.from_inverse(load_table()[:11]))
        gamma, keep = bl.coordinates(rows)
        self.assertEqual(gamma[2], [0, 0, F(2, 3), F(19, 21), F(103, 105), 1, 1, 1, 1])
        self.assertTrue(all(0 <= v <= 1 for r in keep for v in r))

    def test_sweep(self):
        from inverse_generate import generate

        fresh = bl.from_inverse(generate(6))
        self.assertEqual(fresh, bl.from_pressure(series_table()[:7]))

    def test_survival(self):
        rows = bl.from_pressure(series_table()[:15])
        for q in [F(0), F(1, 10), F(41, 100), F(4, 5), F(1)]:
            d = bl.survival(rows, q)
            self.assertEqual(d[1], 1 - q**4)
            self.assertTrue(all(a >= b for a, b in zip(d, d[1:])))
            w = check_trig(q, 14)
            self.assertEqual(
                w, [value * F(comb(2 * n, n), 4**n) for n, value in enumerate(d)]
            )
            if 0 < q < 1:
                self.assertEqual(w, moments(q, 14))

    def test_intervals(self):
        rows = bl.from_pressure(series_table()[:24])
        q = F(2, 5)
        d = bl.survival(rows, q)
        for t in [F(1, 50), F(3, 5), F(1)]:
            for a, b in zip(bl.intervals(d[:9], t), bl.intervals(d, t)):
                self.assertTrue(a[0] <= b[0] <= b[1] <= a[1])

    def test_first_law(self):
        for q in [F(1, 8), F(2, 5), F(9, 10)]:
            A, U0, U1, w0, w1, slack = pc.derivatives(q, 9)
            self.assertEqual(U0[1], q**4)
            self.assertEqual(U1[2], (q**6 - q**8) / 4)
            self.assertEqual(slack[:3], [0] * 3)

    def test_displacements(self):
        q = F(2, 5)
        A, U = pc.small_torus(q)
        B, V0, V1, *_ = pc.derivatives(q, 4)
        self.assertEqual(len(U), 6)
        self.assertEqual((A, U[0, 0], U[1, 0]), (B, V0, V1))
        self.assertEqual(U[1, 1][3], 2 * U[2, 0][3])

    def test_twisted_cycle(self):
        q = F(1, 2)
        for n in [3, 4, 5]:
            edges = [(j, j + 1, q) for j in range(n - 1)] + [(0, n - 1, q)]
            self.assertEqual(check_cover(n, edges, {0}, n), 2 * ((1 - q * q) / 4) ** n)

    def test_two_disjoint_cycles(self):
        E = [
            (0, 1, "1/4"),
            (0, 2, "2/3"),
            (1, 2, "1/3"),
            (2, 3, "1/2"),
            (3, 4, "1/5"),
            (3, 5, "1/2"),
            (4, 5, "2/5"),
        ]
        # k >= 6 is a numerical check of the unrestricted rooted conjecture.
        self.assertTrue(check_cover(6, E, {1, 5}, 3) > 0)

    def test_root_bounds(self):
        for n in (3, 6):
            for a in [F(0), F(1, 7), F(27, 64), F(1)]:
                x, y = te.unit_root(a, n)
                self.assertTrue(x**n <= a <= y**n)

    def test_torus_ratio(self):
        for q in (F(1, 20), F(2, 5), F(3, 4)):
            for m, n in ((3, 3), (3, 6), (4, 4), (4, 8)):
                Z, _ = te.partition(m, n, q, 1)
                ZZ, _ = te.partition(2 * m, n, q, 1)
                Q0 = Z**2 / ZZ - 1
                self.assertTrue(0 < Q0 < 2)
                X = F(2, 3)
                V, M = te.partition(m, n, q, X)
                W, H = te.partition(2 * m, n, q, X)
                Q = V**2 / W - 1
                self.assertTrue(0 < Q < Q0)
                self.assertLessEqual((Q / Q0) ** n, X ** (m * n) * ZZ / W)
                self.assertGreaterEqual(H - M, H * Q / (n * (1 + Q)))

    def test_zero_field_parity(self):
        # Separate numerical comparison with the exact integer traces on both
        # sides of the transition. In the periodic sector the parity switches.
        from mpmath import mp

        with mp.workdps(80):
            for q in (F(1, 5), F(2, 5), F(1, 2), F(4, 5)):
                z = mp.mpf(q.numerator) / q.denominator
                mu = mp.log((1 / z - z) / 2) / 2
                for m, n in ((3, 3), (3, 6), (4, 4), (4, 8)):
                    total = 0
                    for a in (0, mp.mpf("0.5")):
                        e, o = 1, 0
                        for j in range(n):
                            u = mp.pi * (j + a) / n
                            w = m * mp.asinh(
                                mp.sqrt(mp.sin(u) ** 2 + 2 * mp.sinh(mu) ** 2)
                            )
                            b, c = mp.exp(w), mp.exp(-w)
                            e, o = e * b + o * c, o * b + e * c
                        total += e if a or mu >= 0 else o
                    reduced = total * (z * mp.sqrt(2) * mp.exp(mu)) ** (m * n)
                    exact, _ = te.partition(m, n, q, 1)
                    self.assertLess(
                        abs(reduced * exact.denominator / exact.numerator - 1),
                        mp.mpf("1e-65"),
                    )

    def test_torus_trace_by_enumeration(self):
        for q, X in ((F(2, 5), F(1, 4)), (F(4, 5), F(9, 10))):
            E = []
            for x in range(3):
                for y in range(3):
                    v = 3 * x + y
                    for u in (3 * ((x + 1) % 3) + y, 3 * x + (y + 1) % 3):
                        E.append((min(u, v), max(u, v), q))
            G = rc.CheckGraph(9, E)
            exact, marked = [
                sum(v * X**k for k, v in enumerate(G.zz(G.V, marks)))
                for marks in ((), (0,))
            ]
            self.assertEqual(te.partition(3, 3, q, X), (exact, marked / exact))

    def test_interval_crosscheck(self):
        rows = bl.from_pressure(series_table()[:22])
        for q in (F(1, 6), F(2, 5), F(3, 4)):
            B = te.bounds(4, q, F(1, 4))
            (a, b), (r, s) = bl.intervals(bl.survival(rows, q), F(3, 5))
            self.assertTrue(B["M"][0] <= b and a <= B["M"][1])
            u, v = te.ln_bounds(2 / q)
            self.assertTrue(B["p"][0] <= s + v and r + u <= B["p"][1])
            self.assertTrue(B["p"][1] < B["p_L"][0] and B["M"][0] > B["M_L"][1])


if __name__ == "__main__":
    unittest.main()
