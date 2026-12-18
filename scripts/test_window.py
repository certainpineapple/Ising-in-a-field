"""Pressure recovery, endpoint correction and the magnetic change of variable."""

from pathlib import Path
from fractions import Fraction as F
from math import factorial
import json
import unittest
import magnetic_table as mag
from box_strips import cylinder
from box_pressure import orders, solve
from correct_front import defects
from corner_poles import limit, recover, evaluate, reduce_fraction
from family_pressure import extra
from audit_magnetic import independent

ROOT = Path(__file__).resolve().parents[1] / "data"
ROWS = json.loads((ROOT / "pressure46.json").read_text("utf8"))["rows"]
TAB = json.loads((ROOT / "family32.json").read_text("utf8"))


class TestWindow(unittest.TestCase):
    def test_defect(self):
        for m in range(2, 8):
            L, d = orders(m)
            data = {
                (i, j): cylinder(i, j, d) for i in range(1, m + 1) for j in range(i + 1)
            }
            for y in (2, 3):
                tab = {
                    v: [evaluate(r, y, 2**521 - 1) for r in t] for v, t in data.items()
                }
                # Balanced Y evaluation, retaining the sign.
                tab = {
                    v: [t if t < 2**520 else t - 2**521 + 1 for t in row]
                    for v, row in tab.items()
                }
                a = solve(m, d, tab)
                g, h = defects(m, y)
                self.assertEqual(g == 0, m % 3 == 1)
                self.assertEqual(h == 0, m % 3 == 2)
                a[d] += factorial(d) * (g + h)
                for b in range(1, d + 1):
                    self.assertEqual(
                        a[b],
                        factorial(b - 1) * sum(t * y**e for e, t in enumerate(ROWS[b])),
                    )

    def test_rank(self):
        p = 1000000007
        for m in range(2, 7):
            n = limit(m) + 4
            data = {
                (i, j): cylinder(i, j, n) for i in range(1, m + 1) for j in range(i + 1)
            }
            for y in (reduce_fraction(F(2, 3), p), 7):
                for depth in range(6):
                    d = limit(m, False) + depth
                    sol, _ = recover(
                        m,
                        d,
                        data,
                        y,
                        p,
                        leading=depth > 0,
                        extra=extra(TAB, max(0, depth - 1), d, y, p),
                    )
                    self.assertEqual(
                        sol, [evaluate(r, y, p) for r in ROWS[: d + 1]], (m, depth, y)
                    )

    def test_leading(self):
        lc = independent(30, table=ROOT / "pressure46.json")
        self.assertEqual(lc[27], -518387340273522496152)
        self.assertEqual(lc[28], -3590108426628837936484)
        self.assertEqual(lc[29], 24916719234727693875816)

    def test_magnetic(self):
        v = mag.verify(ROWS)
        self.assertEqual(sum(len(v[k]) for k in range(30, 46)), 730)
        self.assertEqual(len(v[45]), 56)
        self.assertEqual(v[45][0], 888332779594493211673347754013103340)
        self.assertEqual(
            mag.lines(v, 27, 45), (ROOT / "magnetic27_45.csv").read_text("ascii")
        )
        self.assertEqual(sum(len(m) for k, m in v.items() if k <= 26), 385)
        self.assertEqual(mag.comparison(v), {j: list(range(19)) for j in (27, 28, 29)})


if __name__ == "__main__":
    unittest.main()
