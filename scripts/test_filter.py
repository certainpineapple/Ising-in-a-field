"""Exact finite checks for Chebyshev reweighting and the moment lower bound."""

from fractions import Fraction as F
from math import prod
import unittest
from corner_filter import alpha_lower, cheb, enclose_b, pressure_error, tilt, weight


class FilterChecks(unittest.TestCase):
    def test_basis(self):
        z = F(7, 11)
        for k in range(12):
            for t in [F(0), z / 5, z / 2, z, F(1)]:
                w = sum(c * t**j for j, c in enumerate(weight(k, z)))
                self.assertEqual(w, (1 + cheb(k, 2 * t / z - 1)) / 2)
                self.assertGreaterEqual(w, 0)
                if t <= z:
                    self.assertLessEqual(w, 1)

    def test_tilt(self):
        mu = [(F(7, 8), F(2, 3)), (F(1, 4), F(1, 6)), (F(3, 8), F(1, 6))]
        u = [sum(p * t**n for t, p in mu) for n in range(20)]
        for k in range(10):
            scaled = [(t, p * (1 + cheb(k, 4 * t - 1)) / 2) for t, p in mu]
            mass = sum(p for _, p in scaled)
            self.assertEqual(
                tilt(u, k, F(1, 2)),
                [sum(p * t**n for t, p in scaled) / mass for n in range(len(u) - k)],
            )

    def test_matching_moments(self):
        # The degree-three extrema can all be represented as rational numbers.
        Z = F(1, 2)
        xs = [Z, 3 * Z / 4, Z / 4, F(0)]
        A = F(3, 4)
        D = cheb(3, 2 / Z - 1)

        def L(j, t):
            return prod((t - y) / (xs[j] - y) for i, y in enumerate(xs) if i != j)

        self.assertEqual(sum(abs(L(j, 1)) for j in range(4)), D)
        delta = F(1, 32) / D
        other = A * prod((1 - x) / (1 + delta - x) for x in xs)
        self.assertGreater(other, F(1, 2))
        w = [A * L(j, 1) * delta / (1 + delta - x) for j, x in enumerate(xs)]
        left = [(F(1), A)] + [(x, -s) for x, s in zip(xs, w) if s < 0]
        right = [(1 + delta, other)] + [(x, s) for x, s in zip(xs, w) if s > 0]

        def moment(measure, n):
            return sum(p * t**n for t, p in measure)

        rest = 1 - moment(left, 0)
        self.assertGreaterEqual(rest, 0)
        for m in [left, right]:
            m.append((F(0), rest))
            self.assertEqual(moment(m, 0), 1)
        # The selected atom weight also cancels the monic interpolation
        # remainder at degree four. The first discrepancy is at degree five.
        for n in range(5):
            self.assertEqual(moment(left, n), moment(right, n))
        self.assertEqual(
            moment(left, 5) - moment(right, 5), -A * delta * prod(1 - x for x in xs)
        )

    def test_endpoint_and_singularity(self):
        self.assertLess(
            pressure_error(23, F(1, 2), alpha_lower(F(1, 2), F(1, 2)), 180),
            F("1.87e-17"),
        )
        # A single atom does not give a regular order-three pencil.
        with self.assertRaises(ValueError):
            enclose_b([F(3, 4) ** k for k in range(4)], F(1, 2), 1)


if __name__ == "__main__":
    unittest.main()
