"""Direct binary ranks, Boolean counts, field normalization and thermodynamic tests."""

from fractions import Fraction as Q
from itertools import product
from math import cosh, exp, sinh, sqrt
import unittest

from evaluate_local import bracket, compute, directed_power, weight
from finite_code import FairBits, RationalBuilder, harmonic_factor
from local_exterior import bonds, boundary_pins, region, disjunction, conjunction
from strip_bounds import bounds, magnetization


def gf2(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def integral(graph, coords, copy):
    """Integral of the log2 cut rank at a fixed direction, by row reduction."""
    v, w = [], []
    for support, axis, d in graph.columns(copy):
        v.append(sum(1 << i for i in support))
        w.append(
            0 if axis == 0 else d * (1 if axis > 0 else -1) * coords[abs(axis) - 1]
        )
    total = gf2(v)
    assert total == graph.vertices - 1
    levels = sorted(set(w))
    value = 0
    for a, b in zip(levels, levels[1:]):
        hi = gf2(x for x, t in zip(v, w) if t >= b)
        lo = gf2(x for x, t in zip(v, w) if t <= a)
        value += (b - a) * (hi + lo - total)
    return value


class CodeTests(unittest.TestCase):
    def test_quotient_moves_ratio_both_ways(self):
        # Coordinates e1,e2,e3,u,v occupy the five low bits. Modding out
        # by w is equivalent to adding w to every tested span.
        def ratio(w):
            counts = [0, 0]
            for x, y in product((-1, 0, 1), repeat=2):
                active = [w] + ([4, 8] if x else []) + ([16] if y else [])
                if x == 1:
                    active += [1, 2]
                if y == 1:
                    active += [1]
                s, j = [gf2(active) == gf2(active + [p + 8 + 16]) for p in (1, 2)]
                if not x or not y:
                    self.assertFalse(s or j)
                self.assertTrue(not j or s)
                counts[0] += s
                counts[1] += j
            return Q(counts[1], counts[0])

        self.assertEqual([ratio(w) for w in (0, 3, 5)], [Q(2, 3), Q(1), Q(1, 2)])

    def test_seam_pair_bound(self):
        # Compute the largest singular value via A^T A without the det formula.
        for k, h in ((0.25, 0.1), (0.5, 0.01), (0.8, 0.4)):
            bound = 2 * sinh(k) / (2 * exp(k) * cosh(2 * h + 6 * k) + 2 * exp(-k))
            upper = sqrt((1 + sqrt(1 - 4 * bound**2)) / 2)
            for i, j in product(range(-3, 4), repeat=2):
                u, v = h + k * i, h + k * j
                a, b, c, d = [
                    exp((k * s * t + u * s + v * t) / 2)
                    for s, t in product((1, -1), repeat=2)
                ]
                x, y, z = a * a + c * c, a * b + c * d, b * b + d * d
                actual = sqrt((x + z + sqrt((x - z) ** 2 + 4 * y * y)) / (2 * (x + z)))
                self.assertLessEqual(actual, upper + 1e-14)
                if i == j == 3:
                    self.assertAlmostEqual(actual, upper, places=13)

    def test_rank_increment_both_signs(self):
        b = FairBits([Q(1, 2)] * 3)
        g = b.graph(disjunction(conjunction(1, 2), -3))
        for levels in ((1, 1, 1), (3, 2, 4)):
            for signs in product((-1, 1), repeat=3):
                for h in (-11, -2, 2, 11):
                    v = [x * y for x, y in zip(signs, levels)] + [h]
                    gain = integral(g, v, True) - integral(g, v, False)
                    s = [i if h > 0 else -i for i in signs]
                    # A fair coin is true for the integer 0 < 1, i.e. negative sign.
                    good = (s[0] < 0 and s[1] < 0) or s[2] > 0
                    expected = min(abs(h), 3 * min(levels)) if good else 0
                    self.assertEqual(abs(h) - gain, expected)
        self.assertEqual(g.angular_fraction(), Q(5, 8))

    def test_two_site_rationals(self):
        q, z = Q(2, 3), Q(27, 56)
        b = RationalBuilder({(0, 0), (1, 0)}, q, z, cap=lambda *_: 1)
        out = b.sample()
        fb = FairBits(b.probabilities)
        self.assertEqual((fb.count, fb.valid_mass), (12, Q(63, 64)))
        s, j = [fb.graph(f).angular_fraction() for f in (out.ok, out.negative[0, 0])]
        self.assertEqual((s, j), (Q(1869, 2048), Q(357, 4096)))
        a = z * q**3
        self.assertEqual(j / s, (a * q + a * a) / (1 + 2 * q * a + a * a))
        self.assertEqual(j / s, Q(17, 178))

    def test_universal_factor(self):
        import mpmath as mp

        with mp.workdps(32):
            self.assertLess(abs(harmonic_factor(1) - (2 - mp.sqrt(2))), mp.mpf("1e-28"))
            for m in (2, 12, 1000):
                self.assertTrue(mp.mpf("0.5") < harmonic_factor(m) < 1)

    def test_power_enclosure(self):
        for x in (Q(0), Q(17, 39), Q(999, 1000), Q(1)):
            for n in (1, 2, 3, 28, 1001):
                self.assertLessEqual(directed_power(x, n, False), x**n)
                self.assertGreaterEqual(directed_power(x, n, True), x**n)

    def test_exact_weights(self):
        q, z = Q(5, 7), Q(3, 8)
        for future, wired in product((False, True), repeat=2):
            sites = region(1, future)
            field = boundary_pins(sites, future, wired)
            total, joint = Q(0), Q(0)
            for bits in product((0, 1), repeat=len(sites)):
                s = dict(zip(sorted(sites), bits))
                broken = sum(s[i] != s[j] for i, j in bonds(sites))
                broken += sum(field[i] * s[i] for i in sites)
                term = q**broken * z ** sum(bits)
                total += term
                joint += s[0, 0] * term
            self.assertEqual(weight(sites, field, q, z), total)
            self.assertEqual(weight(sites, field, q, z, True), joint)
            s, j, _, val = compute(1, future, q, z, wired)
            self.assertEqual(j, tuple(v * joint / total for v in s))
            self.assertEqual(
                val,
                1 / (q * q * z * (1 - joint / total) ** 2)
                if future
                else 1 - 2 * joint / total,
            )

    def test_nested_intervals_and_strip(self):
        q = z = Q(1, 2)
        (p0, _), (_, p1) = bounds(7, q, z)
        m0, m1 = magnetization(7, q, z, pairs=2)
        for future, x, y in ((True, p0, p1), (False, m0, m1)):
            lo, hi = bracket(0, future, q, z)
            for r in (1, 2, 3):
                a, b = bracket(r, future, q, z)
                self.assertTrue(lo <= a <= b <= hi)
                self.assertTrue(a <= y and x <= b)
                lo, hi = a, b


if __name__ == "__main__":
    unittest.main()
