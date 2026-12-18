"""Coefficients, real intervals, exterior cancellations."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import unittest

import strip_shanks as strips
import strip_defect as correction
import strip_real as real
import strip_arithmetic as field35
import end_return
import light_pencil as pencil
import spectrum_products as spectrum

ROOT = Path(__file__).resolve().parents[1] / "data"
REF = ROOT / "pressure46.json"
ROWS = json.loads(REF.read_text("utf8"))["rows"]


def brute(s, k, D):
    pts = [(u, v) for u in range(1, s) for v in range(1, 2 * k) if (u + v) % 2 == 0]
    edges = [
        (1 << i) | (1 << j)
        for i, (u, v) in enumerate(pts)
        for j, (a, b) in enumerate(pts)
        if a == u + 1 and abs(b - v) == 1
    ]
    rows = [[0] * (2 * j + 1) for j in range(D + 1)]
    for m in range(1 << len(pts)):
        t = m.bit_count()
        if t <= D:
            rows[t][2 * t - sum(m & e == e for e in edges)] += 1
    return rows


class Strips(unittest.TestCase):
    def test_open(self):
        for s, D in [(2, 4), (3, 4), (4, 4), (5, 3), (6, 2)]:
            k = D // 2 + 1
            self.assertEqual(
                strips.open_strip(s, D), [brute(s, t, D) for t in (k, k + 1)]
            )

    def test_real_data(self):
        Y, X = F(2, 3), F(1, 4)
        for s in (2, 3, 4, 5, 6):
            for t, (z, a) in enumerate(real.open_data(s, 2, Y, X), 2):
                rows = brute(s, t, strips.count(s, t))
                terms = [
                    sum(x * Y**i for i, x in enumerate(row)) * X**j
                    for j, row in enumerate(rows)
                ]
                self.assertEqual(sum(terms), z)
                self.assertEqual(sum(j * x for j, x in enumerate(terms)), z * a)

    def test_shanks(self):
        for s in range(2, 9):
            D = 2 * s + 4
            rows = strips.build(s, D)
            self.assertEqual(strips.combine(s, rows), ROWS[:D])
            self.assertEqual(correction.corrected(s, rows), ROWS[: D + 1])
            with self.assertRaises(ValueError):
                strips.combine(s, rows, D)

    def test_sign(self):
        for s in [2, 3, 8, 14, 20, 21]:
            l, h = correction.root(s, 48)
            self.assertTrue(F(3, 5) < l < h < 1)
            self.assertGreater(correction.defect(s, l), 0)
            self.assertLess(correction.defect(s, h), 0)
            self.assertLess(h - l, F(1, 2**47))

    def test_neumann(self):
        from math import comb

        for s in range(14):
            self.assertEqual(
                correction.path(s, F(2, 3)), F(4**s, 6) + F(comb(2 * s + 1, s), 9)
            )

    def test_pressure(self):
        self.assertEqual(len(ROWS), 47)
        self.assertEqual(sum(map(len, ROWS[1:])), 2208)
        self.assertEqual(sum(x != 0 for row in ROWS for x in row), 1767)
        self.assertEqual(
            sha256(REF.read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
            "de577fe15608c2d658effe6306fe2083d0e0e119be50a9daf3a43c91b9a5322f",
        )
        for j, row in enumerate(ROWS[1:], 1):
            self.assertEqual(len(row), 2 * j + 1)
            self.assertEqual(row[0], 0)
            self.assertEqual(sum(row), (-1) ** (j - 1))

    def test_interval(self):
        Y, X = F(1, 4), F(1, 3)
        a = field35.enclose(Y, X, table=REF)
        b = field35.enclose(Y, X, table=REF, negative=True)
        self.assertEqual(a["p"], b["p"])
        self.assertEqual(tuple(-t for t in reversed(a["M"])), b["M"])
        self.assertLess(a["p"][1] - a["p"][0], F(25, 10**25))
        self.assertLess(a["M"][1] - a["M"][0], F(23, 10**23))
        for name, l, h in [
            ("p", "1.2661725953115401347514110597", "1.2661725953115401347514134605"),
            ("M", "0.9454840082929980310472469643", "0.9454840082929980310474726232"),
        ]:
            self.assertTrue(F(l) <= a[name][0] <= a[name][1] <= F(h))

    def test_fixed_field(self):
        X = F(1, 12)
        for Y, sign in ((F(1, 4), 1), (F(2, 3), -1)):
            ref = field35.enclose(Y, X, table=REF, bits=240)
            err = real.errors(real.readings(8, 8, Y, X, k=32, bits=240), ref)[8]
            for z, t, m in zip(err, (1, sign, -sign), (13, 27, 36)):
                self.assertTrue(0 < (z.p * t).l < (z.p * t).h < F(1, 10**m))
                self.assertTrue(0 < (z.h * (-t)).l)
                a, b = map(F, real.display(z.p)[1:-1].split(","))
                self.assertTrue(a <= z.p.l <= z.p.h <= b)

    def test_first_return(self):
        for Y in (F(1, 2), F(2, 3), F(1), F(5, 3)):
            for D in (9, 10, 15):
                self.assertTrue(end_return.check(end_return.evaluate(D, Y), REF, Y))

    def test_saved_return(self):
        for Y, name in [(F(1, 2), "half"), (F(2, 3), "two_thirds")]:
            a = json.loads((ROOT / f"return46_{name}.json").read_text("utf8"))
            self.assertEqual(len(a), 47)
            self.assertTrue(end_return.check(a, REF, Y))


class Exterior(unittest.TestCase):
    def test_periodic(self):
        for n, r, s, y, delta in [
            (9, 2, 4, F(1, 2), 916743),
            (7, 3, 2, F(1, 4), 989829),
            (6, 1, 3, F(2, 3), None),
            (4, 0, 4, F(2, 7), None),
        ]:
            a, rows = pencil.plane(n, r, s, y, table=REF)
            if delta is not None:
                self.assertEqual(a["defect"], delta)
            self.assertEqual(len(rows), (r + 1) * (s + 1) + 1)
            self.assertEqual(a["approx"][:-1], a["actual"][:-1])

    def test_open(self):
        for n, r, s, y in [(5, 2, 1, F(1, 2)), (5, 1, 2, F(2, 3)), (3, 0, 3, F(1, 4))]:
            a, rows = pencil.plane(n, r, s, y, periodic=False, table=REF)
            self.assertEqual(len(rows), (r + 1) * (s + 1) + 1)

    def test_grade(self):
        for n, r, s, Y1, Y2, per in [
            (4, 1, 2, F(1, 3), F(4, 7), False),
            (3, 2, 3, F(1, 2), F(1, 2), False),
            (7, 2, 2, F(2, 3), F(3, 7), True),
        ]:
            a = pencil.pencil(n, r, s, Y1, Y2, per, graded=True)
            b = pencil.pencil(n, r, s, Y1, Y2, per, graded=False)
            self.assertEqual(a, b)

    def test_swap(self):
        for per in (True, False):
            a, r = pencil.plane(4, 1, 2, F(1, 2), F(2, 5), per)
            b, t = pencil.plane(4, 1, 2, F(2, 5), F(1, 2), per)
            self.assertEqual(r, t)
            if per:
                self.assertEqual(a["defect"], b["defect"])


class Products(unittest.TestCase):
    def test_dimensions(self):
        from math import comb

        for n in range(3, 15):
            counts = [spectrum.chars(n, h) for h in range(n)]
            self.assertEqual(counts[0][0], 1)
            self.assertTrue(all(c[1] == 1 for c in counts))
            self.assertEqual(
                list(map(sum, zip(*counts))), [comb(n, i) for i in range(n + 1)]
            )
            orbits = set()
            for i in range(1 << n):
                x = i
                for _ in range(n):
                    x = (x >> 1) | ((x & 1) << (n - 1))
                    if x < i:
                        break
                else:
                    orbits.add(i)
            self.assertEqual(sum(counts[0]), len(orbits))

    def test_steps(self):
        n = 4
        Y, X = F(2, 3), F(1, 5)
        step, D = spectrum.steps(n, X, Y)
        for x in range(1 << n):
            row = step([int(i == x) for i in range(1 << n)])
            sx = (x >> 1) | ((x & 1) << (n - 1))
            self.assertEqual(
                [F(z, D) for z in row],
                [
                    X ** i.bit_count()
                    * Y ** ((i & ~x).bit_count() + (i & ~sx).bit_count())
                    for i in range(1 << n)
                ],
            )

    def test_radii(self):
        for X in (F(1, 4), F(1, 3), F(2, 3), F(99, 100)):
            for m in range(9):
                r = spectrum.radius(X, m, 80)
                self.assertGreaterEqual(r ** (m + 1), X ** (4 * m + 2))
                self.assertLess((r - F(1, 2**80)) ** (m + 1), X ** (4 * m + 2))
                self.assertGreaterEqual(spectrum.chebyshev(m, 2 / r - 1), 1)

    def test_ritz(self):
        a = [2 * 3**j + 7 * 2**j + 4 for j in range(13)]
        for d in (2, 3, 4):
            r = spectrum.ritz(a, 2, 2, d, 80, F(3))
            self.assertTrue(r.l <= F(3, 2) <= r.h)

    def test_field(self):
        X, Y = F(1, 3), F(1, 4)
        p = field35.enclose(Y, X, table=REF)["p"]
        s = spectrum.certify(10, 1, 3, Y, X)
        self.assertTrue(s["p"].l < p[0] < p[1] < s["p"].h)
        self.assertEqual((s["m"], s["J"]), (3, 1))
        self.assertLess(s["p"].h - s["p"].l, F(343, 10**13))
        self.assertGreater(spectrum.deficit(X, 10, 7, 0)[0], 3502 * s["delta"])

    def test_cylinder(self):
        for n, Y, X in [
            (3, F(3, 7), F(1, 3)),
            (5, F(1, 3), F(2, 3)),
            (6, F(1, 7), F(1, 9)),
        ]:
            a = spectrum.certify(n, 2, 2, Y, X)
            b = spectrum.certify(n, 10, 0, Y, X)
            self.assertTrue(a["cylinder"].l <= b["cylinder"].h)
            self.assertTrue(a["cylinder"].h >= b["cylinder"].l)
            p = field35.enclose(Y, X, table=REF)["p"]
            self.assertTrue(a["p"].l <= p[1] and p[0] <= a["p"].h)


if __name__ == "__main__":
    unittest.main()
