import unittest
from fractions import Fraction as F
from itertools import product
from ghost_check import verify, energy_covariance
from branch_response import compare, rank_slope


class GhostTests(unittest.TestCase):
    def test_one_site_and_two_sites(self):
        for field in ((F(1, 2), F(1, 3)), (F(1, 4), F(1))):
            for q in (F(1, 2), F(2, 3)):
                u, v, c = verify([(0, 1, q)], field, 0, 1)
                self.assertEqual(v / u, (1 - q) / (1 + q))

    def test_square(self):
        edges = [(i, (i + 1) % 4, F(1, 2)) for i in range(4)]
        self.assertEqual(
            verify(edges, [F(1, 2)] * 4, 0, 2),
            (F(5, 49), F(85, 3969), F(10820, 194481)),
        )
        self.assertEqual(verify(edges, [F(1)] * 4, 0, 2), (F(9, 41), F(81, 1681), 0))

    def test_inhomogeneous_graph(self):
        edges = [(0, 1, F(1, 2)), (1, 2, F(1, 4)), (2, 0, F(5, 6)), (3, 1, F(3, 5))]
        h = [F(2, 5), F(1, 2), F(2, 3), F(1)]
        u, v, c = verify(edges, h, 2, 3)
        self.assertTrue(u * u < v < u)

    def test_two_squares(self):
        ee = [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]
        u, v, c = verify([(i, j, F(1, 2)) for i, j in ee], [F(3, 4)] * 6, 0, 5, False)
        self.assertTrue(u * u < v < u)

    def test_stage_ratios(self):
        q, X = F(1, 2), F(1, 3)
        for diag, L, R in (
            (False, "4.51343607", "4.52390696"),
            (True, "5.88838904", "7.30134505"),
        ):
            (a, b), dm, (l, h) = compare(3, q, X, diag)
            r, d = rank_slope(3, q, X, diag)
            self.assertTrue(0 < a <= b and dm > 0 and 0 < r < 1)
            self.assertTrue(F(L) < l <= h < F(L) + F(1, 10**8))
            self.assertTrue(F(R) < d < F(R) + F(1, 10**8))
            self.assertEqual((dm / (3 * b), dm / (3 * a)), (l, h))

    def test_marked_spin(self):
        q, X = F(2, 3), F(9, 10)
        # All finite differences below are exact rational functions of X.
        for diag in (True, False):
            r, d = rank_slope(3, q, X, diag)
            eps = F(1, 10**7)
            hi = rank_slope(3, q, X + eps, diag)[0]
            lo = rank_slope(3, q, X - eps, diag)[0]
            self.assertLess(abs(d - X * (hi - lo) / (3 * eps * r)), F(1, 10**8))

    def test_edge_covariance(self):
        graph = [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)]
        for f in (F(1), F(1, 3)):
            ee = [
                (i, j, F(1, 2) if k % 2 else F(1, 3)) for k, (i, j) in enumerate(graph)
            ]
            val = energy_covariance(ee, [f] * 6, (0, 3), (2, 5))
            self.assertGreater(val, 0)
            val = energy_covariance(ee, [F(i + 1, 8) for i in range(6)], (0, 1), (4, 5))
            self.assertGreater(val, 0)

    def test_wrong_sign_at_small_width(self):
        for m in (3, 4):
            prob, slope = rank_slope(m, F(2, 3), F(9, 10), True)
            self.assertTrue(0 < prob < 1 and slope < -1)

    def test_minimal_even_flow(self):
        # Summing the choices across three arms gives zero total divergence.
        feasible = [x for x in product((0, 1), repeat=3) if sum(x) % 2 == 0]
        self.assertTrue(all(0 in x for x in feasible))
        self.assertEqual(len(feasible), 4)


if __name__ == "__main__":
    unittest.main()
