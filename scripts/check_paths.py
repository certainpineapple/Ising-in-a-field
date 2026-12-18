"""Independent tests for the two-copy source, cavity and response identities."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import unittest

from plaquette import direct_test, prediction


def torus_data(n, q, z):
    """Enumerate spins without currents. All arithmetic is rational."""
    size = n * n
    edges = [
        (i, j)
        for i in range(size)
        for j in (n * (i // n) + (i + 1) % n, (i + n) % size)
    ]
    hist = Counter()
    for b in range(1 << size):
        broken = sum(((b >> i) ^ (b >> j)) & 1 for i, j in edges)
        hist[b.bit_count(), broken] += 1
    sums = [Q(0)] * 6
    for (neg, broken), count in hist.items():
        w = count * q**broken * z**neg
        s, j = size - 2 * neg, 2 * size - 2 * broken
        for i, v in enumerate((1, s, j, s * s, s * j, j * j)):
            sums[i] += w * v
    _, s, j, ss, sj, _ = [a / sums[0] for a in sums]
    m, c = s / size, j / (2 * size)
    chi, dc = (ss - s * s) / size, (sj - s * j) / (2 * size)
    return m, c, c - m * m, dc - 2 * m * chi


def current_masks(n, edges, sources, q, z):
    """Sum the finite double-current representation on tiny graphs.

    Ghost has index n. For each joint active support F, enumerate total
    parity eta on F. Weights are sinh^2 for even, sinh*cosh for odd.
    """
    es = edges + [(i, n) for i in range(n)]
    needed = sum(1 << i for i in sources)
    weights = [
        (Q(1), (1 - u) ** 2 / (4 * u), (1 - u * u) / (4 * u))
        for u in [q] * len(edges) + [z] * n
    ]
    masses = Counter()
    # Divide only after combining edge weights, to speed up enumeration.
    for choices in product((0, 1, 2), repeat=len(es)):
        parity = 0
        for s, (i, j) in zip(choices, es):
            if s == 2:
                parity ^= (1 << i) | (1 << j)
        if parity != needed:
            continue
        labels = list(range(n + 1))
        w = Q(1)
        for idx, (i, j) in enumerate(es):
            if not choices[idx]:
                continue
            a, b = labels[i], labels[j]
            labels = [a if x == b else x for x in labels]
            w *= weights[idx][choices[idx]]
        rank = n + 1 - len(set(labels))
        masses[tuple(labels)] += w * (1 << (sum(bool(v) for v in choices) - rank))
    return masses


def raw_spin(n, edges, q, z):
    rows = []
    for s in product((-1, 1), repeat=n):
        rows.append((s, q ** sum(s[i] != s[j] for i, j in edges) * z ** s.count(-1)))

    def moment(*indices):
        return sum(w * (-1) ** sum(s[i] == -1 for i in indices) for s, w in rows) / sum(
            w for s, w in rows
        )

    j2 = sum(w for s, w in rows) ** 2 / (4**n * q ** len(edges) * z**n)
    return moment, j2


class TwoCopiesTests(unittest.TestCase):
    def test_connected_slope(self):
        for q, z in (
            (Q(1, 2), Q(1, 2)),
            (Q(2, 5), Q(49, 50)),
            (Q(4, 5), Q(1, 16)),
            (Q(1, 9), Q(1, 40)),
        ):
            m, c, u, du = torus_data(4, q, z)
            t = (1 - q) / (1 + q)
            rate = m * (4 + 12 * t * (1 - c) / (1 - t * c))
            self.assertGreater(-du / u, rate)
            self.assertGreater(rate, 4 * m)

    def test_source_and_ghost(self):
        # Four ordinary sides plus a two-edge path connecting 1 to 3.
        edges = [(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 3)]
        q, z = Q(3, 5), Q(1, 2)
        a, j2 = raw_spin(5, edges, q, z)
        mass = current_masks(5, edges, (0, 1, 2, 3), q, z)
        self.assertEqual(sum(mass.values()), a(0, 1, 2, 3) * j2)
        for i, j, k, l in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
            paired = sum(w for u, w in mass.items() if u[i] == u[j])
            self.assertEqual(paired, j2 * a(i, j) * a(k, l))
        # Two collapsed binary cuts minus the square width, in units 2-sqrt(2).
        diag = Q(0)
        for u, w in mass.items():
            blocks = [{i for i in range(4) if u[i] == b} for b in set(u[:4]) - {u[-1]}]
            diagonal_terms = sum(s in ({0, 2}, {1, 3}) for s in blocks)
            self.assertEqual(diagonal_terms, int(u[0] == u[2] and u[0] != u[1]))
            diag += w * diagonal_terms
        delta = (
            a(0, 1, 2, 3) - a(0, 1) * a(2, 3) + a(0, 2) * a(1, 3) - a(0, 3) * a(1, 2)
        )
        self.assertGreater(delta, 0)
        self.assertEqual(2 * diag, j2 * delta)

    def test_cavity_and_plaquette(self):
        for side, kind in ((6, "square"), (7, "hole")):
            for var in ("z", "w"):
                for fixed in (Q(1, 2), Q(3, 5)):
                    target = prediction(kind, var, fixed)
                    jets = direct_test(side, kind, var, fixed)
                    for label, jet in jets.items():
                        self.assertEqual(jet.leading(), target[label])

    def test_shortest_supports(self):
        for a, b, c, d, forbidden, contacts in (
            ((0, 0), (1, 0), (1, 1), (0, 1), set(), 22),
            ((0, 1), (1, 0), (0, -1), (-1, 0), {(0, 0)}, 20),
        ):
            paths = [[b]]

            def neighbors(p):
                x, y = p
                return {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} - forbidden

            for length in range(1, 7):
                paths = [
                    v + [x] for v in paths for x in neighbors(v[-1]) - {a, c} - set(v)
                ]
                good = [v for v in paths if v[-1] == d]
                self.assertEqual(len(good), 2 if length == 6 else 0)
            for v in good:
                e = {frozenset((x, y)) for x in v for y in neighbors(x)}
                self.assertEqual(len(e), contacts)
                self.assertEqual(sum(pair <= set(v) for pair in e), 6)
                self.assertEqual(sum(neighbors(i) <= set(v) for i in (a, c)), 1)


def torus(length):
    if length < 3:
        raise ValueError("use a simple square torus of side at least 3")
    return [
        (i, (i // length) * length + (i + 1) % length)
        if direction == 0
        else (i, (i + length) % (length * length))
        for i in range(length * length)
        for direction in (0, 1)
    ]

def loop_counts():
    edges = torus(3)
    counts = Counter()
    deg = [0] * 9

    def visit(k, n):
        if k == len(edges):
            if 1 not in deg:
                counts[n, deg.count(3) // 2, deg.count(4)] += 1
            return
        i, j = edges[k]
        visit(k + 1, n)
        deg[i] += 1
        deg[j] += 1
        visit(k + 1, n + 1)
        deg[i] -= 1
        deg[j] -= 1

    visit(0, 0)
    return counts

class LoopTests(unittest.TestCase):
    def test_rational_loop_weights(self):
        # Exact cavity message x, with q,z determined by the fixed point.
        t, x = Q(1, 3), Q(3, 4)
        q = (1 - t) / (1 + t)
        z = (1 - x) / (1 + x) * ((1 + t * x) / (1 - t * x)) ** 3
        m = x * (1 + t) / (1 + t * x * x)
        r = t * (1 - x * x) / (1 - t * t * x * x)
        a = 4 * m * m / (1 - m * m)
        b = (
            ((1 + q) / 2) ** 2
            * ((1 + t * x) ** 4 + z * (1 - t * x) ** 4)
            / (1 + t * x * x) ** 2
        )
        counts = loop_counts()
        weight = sum(
            n * r**e * a**pairs * (1 + a) ** cross
            for (e, pairs, cross), n in counts.items()
        )
        zspin = sum(
            q ** sum(s[i] != s[j] for i, j in torus(3)) * z ** sum(s)
            for s in product((0, 1), repeat=9)
        )
        self.assertEqual(b**9 * weight, zspin)
        ev = sum(n * r**e for (e, pairs, cross), n in counts.items() if not pairs)
        theta = sum(
            e * n * r**e for (e, pairs, cross), n in counts.items() if not pairs
        ) / (18 * ev)
        # All patches on 9 sites overlap, so the single terms suffice.
        u, v = a * r**7 * (1 - theta) ** 17, a * r**8 * (1 - theta) ** 20
        self.assertGreaterEqual(weight, ev * (1 + 18 * (u + v)))


if __name__ == "__main__":
    unittest.main()
