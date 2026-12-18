"""Finite-domain comparisons, row sums, disk limits and quadrature checks."""

from fractions import Fraction as Q
from itertools import product
from math import gcd
import unittest

import mpmath as mp

from amplitude_bounds import amplitude_powers
from screening import (
    constants,
    continuum_bound,
    disk_slope,
    disk_spin,
    mag_direct,
    mag_truncated,
    moments,
    plane_spin,
    pressure_increment,
    tail_probability,
    zero_histogram,
)


def nbrs(x):
    i, j = x
    return ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1))


def box(center, radius):
    return {
        (center[0] + i, center[1] + j)
        for i, j in product(range(-radius, radius + 1), repeat=2)
    }


def direct(sites, q, fields, x, y=None):
    """Spin expectation using independent summation with arbitrary local fields."""
    sites = sorted(sites)
    edges = [
        (i, j)
        for i in range(len(sites))
        for j in range(i)
        if sites[i] in nbrs(sites[j])
    ]
    a = b = 0
    for spins in product((-1, 1), repeat=len(sites)):
        w = q ** sum(spins[i] != spins[j] for i, j in edges)
        for z, s in zip(sites, spins):
            if s == -1:
                w *= fields.get(z, 1)
        a += w * spins[sites.index(x)] * (1 if y is None else spins[sites.index(y)])
        b += w
    return a / b


class ScreeningTests(unittest.TestCase):
    def test_projected_pairs(self):
        # The path visits the inner box again after its first exit.
        # Test existence by local flood fills, independent of the parity proof.
        for slope in (0, 1, -1):
            path = {(i, slope * (i // 2)) for i in range(97)}
            path |= {(i, slope * ((i - 1) // 2)) for i in range(2, 97, 2)}
            if slope:
                path |= {(96, slope * j) for j in range(48, 62)}
                path |= {(j, slope * 61) for j in range(20, 97)}
            a = (96, 48 * slope)
            J, r = 8, 4
            disps = box((0, 0), r) - {(0, 0)}
            counts = {v: 0 for v in disps}
            both_off = 0
            for x in set.union(*(box(p, r) for p in path)):
                # Components of Q_J(x) minus the path.
                queue = [x] if x not in path else []
                seen = set(queue)
                for u in queue:
                    for w in nbrs(u):
                        if w in seen or w in path:
                            continue
                        if max(abs(w[0] - x[0]), abs(w[1] - x[1])) <= J:
                            seen.add(w)
                            queue.append(w)
                for v in disps:
                    y = x[0] + v[0], x[1] + v[1]
                    if y not in seen and max(map(abs, y)) <= 96 + r:
                        counts[v] += 1
                        both_off += x not in path and y not in path
            self.assertGreater(both_off, 0)
            for (i, j), num in counts.items():
                self.assertGreaterEqual(
                    num,
                    abs(a[0] * j - a[1] * i) - 2 * J * (abs(i) + abs(j)) - gcd(i, j),
                )

    def test_field_comparison(self):
        # Remove two vertices of a slit. A detour via the third row survives.
        sites = box((0, 0), 1)
        removed = {(0, -1), (0, 0)}
        x = (-1, 0)
        terminals = [(0, 0), (1, 0), (1, -1)]
        q = Q(1, 2)
        fields = {v: Q(5, 7) for v in sites}
        fields[(1, 1)] *= q
        lower = {**fields, **{v: 1 for v in terminals}}
        u = direct(sites, q, fields, x)
        u0 = direct(sites, q, lower, x)
        b = direct(sites - removed, q, fields, x)
        b0 = direct(sites - removed, q, lower, x)
        self.assertGreaterEqual(u - b, (u - u0) - (b - b0))
        self.assertGreaterEqual(
            u - u0, sum(u - direct(sites, q, {**fields, v: 1}, x) for v in terminals)
        )
        # Bound the detour contribution by conditioning on row y=1.
        bottom = {v for v in sites - removed if v[1] < 1}
        bc = {v: q for v in bottom if v[1] == 0}
        for y in terminals[1:]:
            corr = direct(sites - removed, q, {}, x, y)
            self.assertGreater(corr, 0)
            self.assertLessEqual(
                corr, direct(bottom, q, bc, x) * direct(bottom, q, bc, y)
            )

    def test_gap_and_moments(self):
        for r in range(4):
            for q in (Q(2, 3), Q(1, 2), Q(1, 4)):
                f, p = (zero_histogram(r, q, w) for w in (False, True))

                def delta(z):
                    return mag_direct(p, z) - mag_direct(f, z)

                z, z1 = Q(3, 8), Q(5, 6)
                self.assertGreater(delta(z), 0)
                self.assertLessEqual(
                    delta(z),
                    delta(z1) * (z * (1 + z1) ** 2 / (z1 * (1 + z) ** 2)) ** (r + 1),
                )
                if r == 1:
                    sites = box((0, 0), 1)
                    for wired, hist in ((False, f), (True, p)):
                        fields = {
                            v: z
                            * q ** (int(wired) * sum(y not in sites for y in nbrs(v)))
                            for v in sites
                        }
                        self.assertEqual(
                            mag_direct(hist, z), direct(sites, q, fields, (0, 0))
                        )
                self.assertTrue(
                    all(
                        not (u if i % 2 else v)
                        for i, (u, v) in enumerate(moments(f, 8))
                    )
                )
                with mp.workdps(55):
                    h = mp.log(mp.mpf(z.denominator) / z.numerator) / 2
                    n = (2 * r + 1) ** 2
                    order = int(mp.ceil((h * n + 25) / mp.log(2)))
                    for hist in f, p:
                        est = mag_truncated(hist, h, order)
                        d = mag_direct(hist, z)
                        error = abs(est - mp.mpf(d.numerator) / d.denominator)
                        eps = tail_probability(n, order, h)
                        self.assertLess(error, 2 * eps / (1 - eps))

    def test_normalization(self):
        with mp.workdps(38):
            a = constants(mp.mp.dps)[0]
            self.assertTrue(mp.almosteq(plane_spin([0, 16j]), a / 2))
            self.assertTrue(mp.almosteq(plane_spin([]), 1))
            x = [0, 1, 1j, 1 + 1j]
            self.assertTrue(
                mp.almosteq(plane_spin(x), 2 * plane_spin([4 * t for t in x]))
            )
            ang = 4 * mp.quad(
                lambda t: (7 * mp.sin(t) - mp.cos(t)) / 16,
                [mp.atan(mp.mpf(1) / 7), mp.pi / 2],
            )
            self.assertTrue(mp.almosteq(ang, (mp.sqrt(50) - 1) / 4))
            d = mp.mpf("1.8")
            radial = mp.quad(
                lambda x: a * x ** mp.mpf("1.75") - d * x * x, [0, (a / d) ** 4]
            )
            self.assertTrue(mp.almosteq(radial, a**12 / (33 * d**11)))
            e, err = continuum_bound(10**7)
            self.assertTrue(7.61 < e < 7.63 and 0 < err < 0.00007)

    def test_disk_and_amplitude(self):
        lo, hi = amplitude_powers()
        self.assertGreater(lo, Q(9527, 10000) ** 15)
        self.assertLess(hi, Q(10913, 10000) ** 15)
        with mp.workdps(40):
            a, p, _ = constants(mp.mp.dps)
            self.assertTrue(mp.almosteq(disk_spin([0], 256), p / 2))
            self.assertTrue(
                mp.almosteq(
                    disk_spin([0, mp.mpf(".25")], 1),
                    p
                    * p
                    * (1 - mp.mpf(".25") ** 2) ** (-mp.mpf(".125"))
                    * mp.sqrt(mp.mpf("1.25")),
                )
            )
            for points in ([0, 3], [0, 1j, 1, 1 + 1j]):
                self.assertLess(
                    abs(disk_spin(points, 10**35) - plane_spin(points)),
                    mp.mpf("1.e-28"),
                )
            self.assertTrue(0.09758 < disk_slope(mp.mp.dps) < 0.09759)
            self.assertLess(continuum_bound(10**5, True)[1], 0.009)

    def test_pressure_quadrature(self):
        with mp.workdps(40):
            # Width-one ferromagnetic chain, independently diagonalized.
            for k, h in ((0, 0.25), (0.35, 1), (2, 0.015)):
                e4 = mp.exp(-4 * k)

                def magnet(x):
                    return mp.sinh(x) / mp.sqrt(mp.sinh(x) ** 2 + e4)

                exact = mp.log(
                    (mp.cosh(h) + mp.sqrt(mp.sinh(h) ** 2 + e4)) / (1 + mp.sqrt(e4))
                )
                for n in (4, 9):
                    approx = pressure_increment(mp.mpf(h), n, magnet)
                    self.assertLess(
                        abs(approx - exact),
                        h * magnet(h) * (2 ** (-n) + 18 * (4 / 9) ** n),
                    )


if __name__ == "__main__":
    unittest.main()
