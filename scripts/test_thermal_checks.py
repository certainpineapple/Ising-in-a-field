"""Checks of normalization and finite identities only, not phase exponents."""

import unittest
from math import cosh, exp, log
import numpy as np
import mpmath as mp
from thermal_checks import (
    K_C,
    complex_edges,
    cylinder,
    enumerate_torus,
    mixed_cylinder,
    spin_examples,
    torus_values,
)


class ThermalChecks(unittest.TestCase):
    def test_even_and_odd_deletion(self):
        self.assertEqual(spin_examples(), (8, 32))

    def test_centre_phase_including_cut(self):
        for salt in (0, 1, 2):
            self.assertEqual(complex_edges(salt), (4, 4))

    def test_four_signed_factors(self):
        with mp.workdps(42):
            c = mp.asinh(1) / 2
            for n in (3, 4):
                for K in (c - mp.mpf(".04"), c, c + mp.mpf(".03")):
                    lhs = torus_values(n, K)
                    rhs = enumerate_torus(n, K)
                    for a, b in zip(lhs, rhs):
                        self.assertLess(abs(a - b), mp.mpf("1.e-34"))

    def test_cylinder_dense(self):
        for n in (3, 4, 6):
            for K, H in ((0.27, 0.04), (K_C, 0.045), (0.55, 0.11)):
                # Independent symmetric transfer with half row energies.
                spins = 1 - 2 * np.array(
                    [[(i >> j) & 1 for j in range(n)] for i in range(1 << n)]
                )
                horiz = (spins * np.roll(spins, 1, axis=1)).sum(axis=1)
                field = spins.sum(axis=1)
                B = spins @ spins.T + (horiz[None, :] + horiz[:, None]) / 2
                T = np.exp(K * B + H * (field[None, :] + field[:, None]) / 2)
                eig, U = np.linalg.eigh(T)
                u = U[:, -1]
                t = eig[-1]
                vec = U.T @ ((B * T) @ u)
                first = vec[-1]
                second = u @ ((B * B * T) @ u) + 2 * np.sum(
                    vec[:-1] ** 2 / (t - eig[:-1])
                )
                exact = (log(t) / n, first / t / n, (second / t - (first / t) ** 2) / n)
                got, _ = cylinder(n, K, H, tol=2e-13)
                for x, y in zip(exact, got):
                    self.assertLess(abs(x - y), 2e-10)

    def test_independent_spins(self):
        # At K=0, two adjacent edges share a fluctuating spin.
        H = 0.27
        t = (exp(2 * H) - 1) / (exp(2 * H) + 1)
        (p, e, c), _ = cylinder(7, 0.0, H)
        self.assertAlmostEqual(p, log(2 * cosh(H)), 12)
        self.assertAlmostEqual(e, 2 * t * t, 12)
        self.assertAlmostEqual(c, 2 * (1 - t**4) + 12 * (t * t - t**4), 11)

    def test_mixed_response(self):
        # H d_H [2 + 12 t^2 - 14 t^4] at independent spins.
        for H in (0.03, 0.14, 0.4):
            t = np.tanh(H)
            exact = H * (24 * t - 56 * t**3) * (1 - t * t)
            val, _ = mixed_cylinder(5, 0.0, H, step=1 / 256)
            self.assertLess(abs(val - exact), 1e-8)


if __name__ == "__main__":
    unittest.main()
