"""Exhaustive angular cell controls and floating-point Ising comparisons."""

import unittest
from itertools import product
from math import cos, exp, fsum, log, pi, prod, sin

from local_exterior import (
    Builder,
    bonds,
    pins,
    divide,
    region,
    recover,
    seam,
    safe_cap,
    trial_cap,
    sector_error,
)


def spin_measure(sites, k, h, boundary):
    sites = sorted(sites)
    ed = bonds(set(sites))
    weights = {
        s: exp(
            sum((h + k * boundary[v]) * x for v, x in zip(sites, s))
            + k * sum(s[sites.index(i)] * s[sites.index(j)] for i, j in ed)
        )
        for s in product((-1, 1), repeat=len(sites))
    }
    z = fsum(weights.values())
    return z, {s: w / z for s, w in weights.items()}


def formula(f, bits):
    if type(f) is bool:
        return f
    if type(f) is int:
        return bits[abs(f) - 1] == (f > 0)
    op, args = f
    if op == "not":
        return not formula(args, bits)
    fn = all if op == "and" else any
    return fn(formula(a, bits) for a in args)


def direction(probs, bits):
    # One interior point per choice of same/opposite signs in each plane.
    # Flipping both signs does not change the Boolean atom.
    d = []
    for p, bit in zip(probs, bits):
        angle = pi * (p - bit) / 2
        d.extend((cos(angle), sin(angle)))
    return d + [1.0]


def survival(sites, k, h, fields, cap):
    # Compute acceptance another way, via independently enumerated partitions.
    if len(sites) == 1:
        return 1.0
    children = divide(sites)
    count = len(seam(sites, children))
    z = spin_measure(sites, k, h, fields)[0]
    acceptance = (
        exp(-k * count) * z / prod(spin_measure(c, k, h, fields)[0] for c in children)
    )
    trial = acceptance * prod(survival(c, k, h, fields, cap) for c in children)
    return 1 - (1 - trial) ** cap(count, k, h)


class LocalExteriorTests(unittest.TestCase):
    def check_cells(self, sites, count):
        k, h = 0.42, 0.17
        cap = lambda edges, k, h: count
        b = Builder(sites, k, h, cap)
        out = b.sample()
        events = [out.ok, out.negative[0, 0]]
        probes = [b.probe(e) for e in events]
        p = b.probabilities
        sums = [[], []]
        for bits in product((0, 1), repeat=len(p)):
            d = direction(p, bits)
            mass = prod(a if w else 1 - a for a, w in zip(p, bits))
            for pr, event, terms in zip(probes, events, sums):
                result = not pr.connects(d)
                self.assertEqual(result, formula(event, bits))
                if result:
                    terms.append(mass)
        ok, neg = map(fsum, sums)
        self.assertAlmostEqual(ok, survival(sites, k, h, pins(sites), cap), places=12)
        _, mu = spin_measure(sites, k, h, pins(sites))
        idx = sorted(sites).index((0, 0))
        target = fsum(value for s, value in mu.items() if s[idx] == -1)
        self.assertAlmostEqual(neg / ok, target, places=13)
        self.assertAlmostEqual(
            recover(ok, neg, k, h, True), 2 * k + h - log(1 - target), places=13
        )
        self.assertAlmostEqual(recover(ok, neg, k, h, False), 1 - 2 * target, places=13)

    def test_single_site_and_retries(self):
        self.check_cells({(0, 0)}, 1)
        self.check_cells({(0, 0), (1, 0)}, 3)

    def test_square(self):
        self.check_cells({(0, 0), (1, 0), (1, 1), (0, 1)}, 1)

    def test_lexicographic_past(self):
        self.check_cells(region(1, True), 1)

    def test_caps(self):
        for s in (1, 2, 4, 6, 10):
            for k, h in ((0.08, 0.025), (0.5, 0.4), (3.1, 0.003)):
                z = exp(-2 * h)
                low = (1 - (1 - exp(-2 * k)) * 2 * z / (1 + z) ** 2) ** s
                self.assertLessEqual(trial_cap(s, k, h), safe_cap(s, k, h))
                self.assertGreaterEqual(1 - (1 - low / 2) ** trial_cap(s, k, h), 0.875)
        for future in (False, True):
            a = region(1, future)
            self.assertGreater(survival(a, 0.44, 0.2, pins(a), trial_cap), 0.875)

    def test_independent_pin_chain(self):
        # No radius approximation. The finite identity must telescope exactly.
        k, h = 0.37, 0.21
        original = region(1, False)
        m = sum(pins(original).values())
        left = sorted(original, key=lambda v: (v[1], v[0]))
        z, _ = spin_measure(original, k, h, pins(original))
        base = k * (len(bonds(original)) + m) + h * len(original)
        correction = 0.0
        while left:
            _, mu = spin_measure(left, k, h, pins(set(left)))
            idx = sorted(left).index(left[0])
            correction -= log(fsum(value for s, value in mu.items() if s[idx] == 1))
            left.pop(0)
        self.assertAlmostEqual(log(z), base + correction, places=12)

    def test_finite_sector_bound(self):
        self.assertLess(sector_error(100, 10**12), 0.002)
        self.assertEqual(sector_error(100, 2), 1.0)


if __name__ == "__main__":
    unittest.main()
