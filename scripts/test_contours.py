"""Finite contour and strong-field response consistency checks."""

from fractions import Fraction as F
import unittest
from math import prod as product
from contour_area import area_counts, lattice_counts
from contour_tail import bounds as tails, geom, coarse, ceiling_power, finite
from contour_response import solve, uniform
from inverse_bounds import bounds


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def direct_area(n):
    c = [0] * (n * n // 16 + 1)

    def step(k, x, y, first, last, v):
        if abs(x) + abs(y) > k:
            return
        if not k:
            if not (first - last) % 4 == 2 and v >= 0:
                assert v % 2 == 0
                c[v // 2] += 1
            return
        for d, (i, j) in enumerate([(1, 0), (0, 1), (-1, 0), (0, -1)]):
            if k < n and (d - last) % 4 == 2:
                continue
            step(k - 1, x + i, y + j, d if k == n else first, d, v + x * j - y * i)

    step(n, 0, 0, None, None, 0)
    return tuple(c)


class Contours(unittest.TestCase):
    def test_areas(self):
        for l, row in area_counts(12).items():
            self.assertEqual(direct_area(l), row)
        self.assertEqual(area_counts(12)[8], (64, 0, 20, 48, 8))
        self.assertEqual(sum(dict(lattice_counts(8)).values()), 248)

    def test_closed_bounds(self):
        z = F(5, 16)
        s = dict(lattice_counts(200))
        x = 3 * z
        A = sum(z**l * c / 2 for l, c in s.items()) + F(2, 3) * x**201 / (1 - x)
        B = sum(z**l * c * l / 32 for l, c in s.items()) + x**201 * (
            201 + x / (1 - x)
        ) / (24 * (1 - x))
        self.assertLess(A, F(3, 32))
        self.assertLess(B, F(1, 17))

    def test_sums(self):
        self.assertEqual(geom(F(2), 1), (F(1), F(2), F(6), F(26)))
        with self.assertRaises(ArithmeticError):
            coarse(F(1, 4), F(1001, 1000), F(73, 100))
        x = tails()
        self.assertLess(x[F(1, 4)][3] * 256, F("0.1916"))
        self.assertLess(x[F(1, 5)][2], F("3.069e-10"))
        self.assertLess(x[F(1, 10)][1], F("1.927e-22"))

    def test_response(self):
        r = uniform(F(1, 5))[1]
        self.assertLess(r["M"], F("1.22e-11"))
        self.assertLess(r["chi"], F("1.924e-7"))
        for q in [F(1, 10), F(1, 5), F(1, 4)]:
            z = solve(q, 1)
            self.assertEqual(z["dp"], (0, 0))
            for y in [F(1, 2), F(999999, 10**6)]:
                a = solve(q, y)
                b = bounds(q, y)
                self.assertTrue(all(overlap(a[k], b[k]) for k in ("M", "p", "dp")))
                self.assertGreater(a["M_minus_M0"][0], 0)
                self.assertGreater(a["dp_minus_M0h"][0], 0)
                self.assertTrue(a["chi"][1] >= a["chi"][0] > 0)
                self.assertTrue(a["minus_M2"][1] >= a["minus_M2"][0] > 0)


def boundary(cells):
    result = set()
    for x, y in cells:
        a, b, c, d = (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)
        result.symmetric_difference_update({(a, b), (b, c), (d, c), (a, d)})
    return frozenset(result)


def parts(edges):
    edges = set(edges)
    out = []
    while edges:
        block = {edges.pop()}
        vertices = set(next(iter(block)))
        while True:
            nxt = {e for e in edges if vertices.intersection(e)}
            if not nxt:
                break
            for e in nxt:
                vertices.update(e)
            edges.difference_update(nxt)
            block.update(nxt)
        out.append(frozenset(block))
    return out


def cases():
    board = [(i, j) for i in range(3) for j in range(3)]
    states = []
    for mask in range(512):
        cells = {s for k, s in enumerate(board) if mask & (1 << k)}
        walls = parts(boundary(cells))
        states.append((cells, walls))
    shapes = {w for _, walls in states for w in walls}
    verts = {w: set().union(*w) for w in shapes}
    odd = {
        w: {
            (x, y)
            for x, y in board
            if sum(u == a and v == y and u > x for (u, v), (a, b) in w) % 2
        }
        for w in shapes
    }
    return states, verts, odd


class Nested(unittest.TestCase):
    def test_rectangle(self):
        states, verts, odd = cases()
        q = F(1, 5)
        # Single-site contours touch at the corner of a checkerboard pair.
        self.assertEqual(len(parts(boundary({(0, 0), (1, 1)}))), 1)
        outer = boundary({(x, y) for x in range(3) for y in range(3)})
        inner = boundary({(1, 1)})
        self.assertEqual(len(parts(outer ^ inner)), 2)
        for wall, cells in odd.items():
            self.assertEqual(boundary(cells), wall)
            self.assertLessEqual(16 * len(cells), len(wall) ** 2)
        # In this box only the full perimeter can enclose a disjoint wall.
        for wall, cells in odd.items():
            inside = [
                v for v in odd if odd[v] < cells and verts[wall].isdisjoint(verts[v])
            ]
            self.assertEqual(inside, [inner] if wall == outer else [])
        for cutoff, w, x in [
            (8, F(0), F(2, 3)),
            (12, F(3, 7), F(6, 5)),
            (20, F(1), F(4, 5)),
        ]:
            weights = {
                g: q ** len(g) * (w if len(g) == cutoff else 1)
                if len(g) <= cutoff
                else 0
                for g in odd
            }
            activity = {g: z * x ** len(odd[g]) for g, z in weights.items()}
            activity[outer] *= (1 + weights[inner] / x) / (1 + weights[inner] * x)
            spin = sum(
                x ** len(cells) * product(weights[g] for g in walls)
                for cells, walls in states
            )
            gas = sum(product(activity[g] for g in walls) for _, walls in states)
            self.assertEqual(spin, gas)

    def test_radii(self):
        for a in (1, 1571, 70000):
            r = 1 + F(a, 10000)
            z = ceiling_power(r)
            self.assertTrue((z - F(1, 10**7)) ** 25 < r**26 <= z**25)
        self.assertRaises(
            ValueError, finite, area_counts(96), F(1, 4), F(21, 20), [0] * 47
        )
        self.assertRaises(
            ArithmeticError, finite, area_counts(96), F(1, 4), F(21, 20), [70000] * 47
        )
        self.assertRaises(ValueError, solve, F(1, 3), F(1, 2))


if __name__ == "__main__":
    unittest.main()
