import unittest
from itertools import combinations, product
import math
import numpy as np

from polar_rotations import (
    tilt,
    radius,
    matrix,
    finite_data,
    finite_binary,
    finite_average,
    first_two,
)
from polar_series import coefficients


def spin_enum(w, h, K, H):
    n = w * h
    s = (1 - 2 * ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1)).reshape(-1, h, w)
    cuts = (s != np.roll(s, 1, axis=1)).sum(axis=(1, 2))
    cuts += (s[:, :, 1:] != s[:, :, :-1]).sum(axis=(1, 2))
    return np.exp(-2 * K * cuts + H * (s.sum(axis=(1, 2)) - n)).sum()


def skew_torus(L, q):
    # Real space with periods L(1,1), L(1,-1).
    n = 2 * L * L
    even = np.arange(0, n, 2)
    shifts = (
        np.roll(even.reshape(L, L), 1, axis=1),
        np.roll(even.reshape(L, L), (1, 1), axis=(0, 1)),
        np.roll(even.reshape(L, L), 1, axis=0),
        even,
    )
    mats, edges = [], []
    for i, f in enumerate(shifts):
        other = f.flatten() + 1
        mat = np.zeros((n, n))
        mat[even, other], mat[other, even] = 1.0, -1.0
        if i % 2:
            mat = q * np.eye(n) + math.sqrt(1 - q * q) * mat
        else:
            offset = n if i > 0 else 0
            edges.extend(list(zip(even + offset, other + offset)))
        mats.append(mat)
    return mats, edges


def explicit_moments(L, K, H, b):
    q, c, rho, _ = tilt(K, H)
    layers, edges = skew_torus(L, q)
    n = len(edges)
    base = matrix(layers, c, b)
    choices = [matrix(layers, c, x) for x in (-math.sqrt(rho), math.sqrt(rho))]
    norm = np.linalg.det(base)

    def avg(*sites):
        mats = []
        for val in product(choices, repeat=len(sites)):
            mat = base.copy()
            for site, alt in zip(sites, val):
                ix = list(edges[site])
                mat[ix] = alt[ix]
            mats.append(mat)
        return np.linalg.det(mats).mean() / norm

    single = [avg(i) for i in range(n)]
    x = sum(v - 1 for v in single)
    y = sum(avg(i, j) - single[i] * single[j] for i, j in combinations(range(n), 2))
    y -= sum((v - 1) ** 2 for v in single) / 2
    return 2 * K + H - math.log1p(c * c * rho) + math.log(norm) / n, x / n, y / n


class PolarRotationsTest(unittest.TestCase):
    def test_complex_bias(self):
        K, H = 0.22, 0.47
        q, c, rho, _ = tilt(K, H)
        t = math.exp(-H)
        r = math.sqrt(1 - q * q)
        self.assertAlmostEqual(
            math.sqrt(rho) * (1 - c * c) / (1 + rho * c * c), t * r, 14
        )
        beta = math.asinh(math.sinh(H) / r)
        for psi in np.arange(9) * 2 * math.pi / 9:
            a = math.cosh(beta) * math.cos(psi) - 1j * math.sinh(beta) * math.sin(psi)
            X, Y = 1j * np.exp(1j * psi), -1j * np.exp(1j * psi)
            self.assertLess(
                abs(1 + rho * X * Y + 1j * math.sqrt(rho) * a * (X - Y)), 1e-14
            )
        # Vertical signs on the 2 by 4 cylinder. Locate zeros in the
        # *common* bias using an independent discrete Fourier transform.
        base, B = finite_data(2, 4, q, c, 0.0)
        n = len(B) // 2
        signs = np.array(list(product((1, -1), repeat=n)))
        data = base * np.linalg.det(
            np.eye(2 * n) + math.sqrt(rho) * signs.repeat(2, axis=1)[:, :, None] * B
        )
        angles = np.exp(2j * np.pi * np.arange(n + 1) / (n + 1))
        vals = [np.prod(1 + v * signs, axis=1) @ data / 2**n for v in angles]
        poly = np.fft.fft(vals) / (n + 1)
        poly[abs(poly) < 1e-12] = 0
        roots = np.roots(poly[::-1])
        self.assertTrue(len(roots) > 0)
        self.assertTrue(
            np.all(
                (roots.real / math.cosh(beta)) ** 2
                + (roots.imag / math.sinh(beta)) ** 2
                >= 1 - 1e-10
            )
        )

    def test_binary(self):
        for K, H in ((0.1, 0.4), (0.38, 0.1), (0.3, 1.2)):
            q, c, rho, b = tilt(K, H)
            for h in (0.0, -0.02):
                base, B = finite_data(2, 4, q, c, b, source=h)
                Z = finite_binary(base, B, b, rho) / (1 + c * c * rho) ** 8
                self.assertAlmostEqual(Z, spin_enum(2, 4, K, H + h), 11)

    def test_polynomial_disk(self):
        K, H = 0.14, 0.49
        q, c, rho, b = tilt(K, H)
        self.assertLess(rho, radius(c, rho, b))
        self.assertLess(radius(c, rho, b), math.exp(-2 * H))
        source = 0.005j
        base, B = finite_data(1, 4, q, c, b, source)
        roots = np.exp(2j * np.pi * np.arange(5) / 5)
        vals = [finite_average(base, B, b, rho, v) for v in roots]
        coef = np.fft.fft(vals) / 5
        self.assertTrue(
            np.all(abs(np.roots(coef)) < radius(c, rho, b, abs(source)) + 1e-10)
        )

    def test_momentum_sampling(self):
        for K, H in ((0.04, 0.4), (0.42, 0.13)):
            b = tilt(K, H)[3]
            np.testing.assert_allclose(
                first_two(K, H, L=3, b=b),
                explicit_moments(3, K, H, b),
                rtol=0.0,
                atol=2e-13,
            )

    def test_independent_chain_limit(self):
        for K, H in ((0.04, 0.4), (0.42, 0.13), (0.3, 1.2)):
            q, c, rho, _ = tilt(K, H)
            lam, p, M = coefficients(q, c, 2)
            coeff = (
                2 * K + H + math.log(lam) - math.log1p(c * c * rho),
                p[1] * rho,
                p[2] * rho**2,
            )
            np.testing.assert_allclose(
                first_two(K, H, b=0.0), coeff, rtol=0.0, atol=1e-12
            )
            step = 1e-5
            mag = (
                np.array(first_two(K, H, b=0.0, source=step))
                - np.array(first_two(K, H, b=0.0, source=-step))
            ) / (2 * step)
            np.testing.assert_allclose(
                mag, [M[i] * rho**i for i in range(3)], rtol=0, atol=2e-9
            )


if __name__ == "__main__":
    unittest.main()
