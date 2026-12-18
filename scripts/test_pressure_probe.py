"""Finite controls for the pressure probe and the block-optimal envelope."""

import unittest
from itertools import product
from math import cos, exp, fsum, log, pi, sin

from pressure_probe import make_probe, torus


def partition(n, edges, k, h):
    return fsum(
        exp(k * sum(s[i] * s[j] for i, j in edges) + h * sum(s))
        for s in product((-1, 1), repeat=n)
    )


def angular_cells(q):
    # The signs of cos(t) and cos(t-pi*q) change only at these four points.
    angles = sorted([(u + v * q) * pi for u in (0.5, 1.5) for v in (0, 1)])
    for a, b in zip(angles, angles[1:] + [angles[0] + 2 * pi]):
        t = (a + b) / 2
        yield (cos(t), sin(t)), (b - a) / (2 * pi)


class PressureProbeTests(unittest.TestCase):
    def test_placement_size(self):
        probe = make_probe(16, torus(4), 0.6, 0.12)
        self.assertEqual(
            (probe.rows, probe.dimensions, len(probe.columns)),
            (28 * 16 + 1, 7 * 16, 38 * 16 + 1),
        )
        for _, _, x in probe.columns[:-1]:
            self.assertAlmostEqual(sum(a * a for _, a in x), 1)

    def test_all_angular_cells(self):
        n, edges, k, h = 3, [(0, 1), (1, 2)], 0.68, 0.21
        probe = make_probe(n, edges, k, h)
        terms = []
        for cells in product(*(angular_cells(exp(-2 * x)) for x in [k, k, h, h, h])):
            weight = 1 / 2**n
            direction = []
            for xy, prob in cells:
                weight *= prob
                direction.extend(xy)
            for s in product((-1, 1), repeat=n):
                if not probe.connects(list(s) + direction):
                    terms.append(weight)
        target = partition(n, edges, k, h) / (2**n * exp(k * len(edges) + h * n))
        self.assertAlmostEqual(fsum(terms), target, places=14)

    def test_optimum_block_acceptance(self):
        k, h = 0.41, 0.13
        edges = torus(4)
        block = [(0, 1), (2, 3), (0, 2), (1, 3)]
        seam = [
            (i, j) for i, j in edges if i // 8 != j // 8 or i % 4 // 2 != j % 4 // 2
        ]
        self.assertEqual(len(seam), 16)
        full = partition(16, edges, k, h)
        z = partition(4, block, k, h)
        answer = full / (exp(k * len(seam)) * z**4)
        block_prob = {
            s: exp(h * sum(s) + k * sum(s[i] * s[j] for i, j in block)) / z
            for s in product((-1, 1), repeat=4)
        }

        def blocks(s):
            for t in (0, 2, 8, 10):
                yield tuple(s[t + i] for i in (0, 1, 4, 5))

        def proposal(s):
            r = 1
            for b in blocks(s):
                r *= block_prob[b]
            return r

        avg = fsum(
            proposal(s) * exp(-2 * k * sum(s[i] != s[j] for i, j in seam))
            for s in product((-1, 1), repeat=16)
        )
        self.assertAlmostEqual(avg, answer, places=14)
        kl, plane = 0, (0, 1, 1, 0)
        alt = {s: (2 * p + 1 / 16) / 3 for s, p in block_prob.items()}
        for b, p in block_prob.items():
            s = tuple(b[plane[x] + 2 * plane[y]] for y in range(4) for x in range(4))
            self.assertTrue(all(s[i] == s[j] for i, j in seam))
            likelihood = exp(k * sum(s[i] * s[j] for i, j in edges) + h * sum(s)) / full
            self.assertAlmostEqual(proposal(s) / likelihood, answer, places=14)
            kl += p * (log(likelihood) - sum(log(alt[c]) for c in blocks(s)))
        penalty = 4 * sum(p * log(p / alt[b]) for b, p in block_prob.items())
        self.assertAlmostEqual(kl, -log(answer) + penalty, places=12)


if __name__ == "__main__":
    unittest.main()
