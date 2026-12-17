"""Integer recovery, interval evaluation and finite-length cancellation."""

from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from unittest import TestCase, main
import json
import axis_poles as ap
import axis_recurrence as ar
import axis_boxes as boxes
import axis_table as table
import axis_sweep as sweep
import axis_field as marked
from rod_field import Response, rod_log, evaluate as strip
from rod_pressure import pressure

ROOT = Path(__file__).resolve().parents[1] / "data"
ALL = list(ar.read(ROOT / "axis8.json"))


class TestPoles(TestCase):
    def test_degrees(self):
        expected = [1, 4, 8, 14, 23, 34, 50, 71, 98, 131, 174, 224]
        self.assertEqual([ar.degrees(i)[1] for i in range(1, 13)], expected)
        for b in range(1, 25):
            dx, dz = ar.degrees(b)
            self.assertEqual(len(ap.denominator(b, 5)), dz + 1)
            self.assertLessEqual(dz, dx)


class TestReconstruction(TestCase):
    def test_saved(self):
        self.assertEqual(len(ALL), 8)
        self.assertEqual(ALL[:6], list(ar.read(ROOT / "axis6.json")))
        for b, N, D, moduli in ALL:
            self.assertEqual(D, ar.denominator(b))
            self.assertGreater(prod(moduli), 2 * ar.height(b))
            self.assertEqual(
                (max(i for i, j in N), max(j for i, j in N)), ar.degrees(b)
            )
            self.assertTrue(max(abs(t) for t in N.values()) <= ar.height(b))
            # Check all coefficients of the inversion identity.
            dx, dz = ar.degrees(b)
            s = D[dx, dz]
            for i in range(dx + 1):
                for j in range(dz + 1):
                    self.assertEqual(
                        N.get((i, j), 0) + s * N.get((dx - i, dz - j), 0),
                        -D.get((i, j), 0),
                    )

    def test_fresh(self):
        for b, N, D, ps in ALL[:5]:
            self.assertEqual(ar.generate(b), (N, D, ps))

    def test_rational(self):
        for X, Z in ((F(2, 7), F(3, 11)), (F(1, 4), F(1, 9)), (F(4, 5), F(1, 5))):
            h = rod_log(8, X, Z)
            for b, N, D, _ in ALL:
                f = sum(comb(b - 1, i - 1) * h[i] for i in range(1, b + 1))
                self.assertEqual(ar.value(N, X, Z), b * f * ar.value(D, X, Z))

    def test_all_boxes(self):
        self.assertEqual(boxes.check(17), 380)
        a = table.isotropic()
        self.assertEqual(table.compare(a), (323, 57, 133))
        self.assertEqual(
            a, json.loads((ROOT / "axis17.json").read_text(encoding="utf8"))["rows"]
        )

    def test_after_initial(self):
        self.assertEqual(boxes.check_recurrence(8, 80), 80)
        for b, N, D, _ in ALL[:5]:
            X = F(1, 4)
            a = ar.degrees(b)[1] + 4
            col = list(table.scaled_columns(b, a))[-1]
            self.assertEqual(
                sum(v * X**i for i, v in enumerate(col)),
                b * ar.coefficient(b, N, D, X, a),
            )

    def test_high_area(self):
        for b in range(2, 9):
            for a, poly in enumerate(table.scaled_columns(b, 12), 1):
                if a >= b:
                    for L in range(a + b - 1):
                        self.assertEqual(poly[a * b - L], b * pressure(a, b, L))


class TestSweep(TestCase):
    def test_joint(self):
        for m in (2, 3, 4):
            a = sweep.Horizontal(5, 7, 4, 65521, False)
            b = sweep.Horizontal(5, 7, 4, 65521, True)
            self.assertEqual(list(a.rectangles(m, 7)), list(b.rectangles(m, 7)))

    def test_filter(self):
        for n in (1, 2, 4):
            X, Z = F(1, 4), F(3, 5)
            g = sweep.Horizontal(X, Z, n)
            c = g.weights()[-1]
            self.assertEqual(len(c), 1 + comb(n + 2, 3))
            self.assertEqual(sum(c), 1)
            for k in range(1, n + 1):
                for l in range(1, k + 1):
                    h = X**k * Z**l
                    for r in range(n - k + 1):
                        self.assertEqual(
                            sum(a * i**r * h**i for i, a in enumerate(c)), 0
                        )

    def test_contract(self):
        for args in (
            (3, F(1, 4), F(2, 3), 0, False),
            (3, F(3, 10), F(2, 7), 0, True),
            (5, 5, 7, 1000003, False),
            (4, 7, 3, 65521, True),
        ):
            _, r = sweep.verify(*args)
            self.assertTrue(r >= 1)

    def test_marked(self):
        for X, Z in ((F(1, 16), F(1, 64)), (F(1, 3), F(3, 7))):
            a, _ = marked.directional(3, X, Z)
            b = rod_log(3, Response(X, X, X), Z)
            self.assertEqual([(x.a, x.b, x.c) for x in a], [(x.a, x.b, x.c) for x in b])

    def test_physical(self):
        X, Y, Z = F(1, 16), F(1, 16), F(1, 9)
        self.assertEqual(table.evaluate(X, Y, Z, n=5), strip(X, Y, Z, 5)[2])
        self.assertEqual(table.evaluate(X, Y, Z, n=2), marked.evaluate(X, Y, Z, 2)[1])
        lo = table.evaluate(X, Y, Z, n=5)
        hi = table.evaluate(X, Y, Z, n=8)
        for k, (l, u) in hi.items():
            self.assertTrue(lo[k][0] <= l <= u <= lo[k][1])


if __name__ == "__main__":
    main()
