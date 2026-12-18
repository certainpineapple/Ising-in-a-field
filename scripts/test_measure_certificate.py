import unittest
import json
from fractions import Fraction as F
from anchor_table import farey, rational_pairs
from fixed_field_comparison import ordinary
from four_anchors import both
from measure_certificate import (
    check_all,
    build,
    bernstein,
    split,
    global_lower,
    U,
    HERE,
)
from measure_witness import validate
from moment_witness import all_witnesses, check_nonpositive, upper_polynomial
from strip_bounds import bounds, half_log
from two_temperatures import physical


class MeasureTests(unittest.TestCase):
    def test_origin(self):
        for w in (F(3, 5), F(8, 27), F(1, 2)):
            n = 6
            self.assertEqual(both(0, w, n, terms=256), ordinary(0, w, n, terms=256))

    def test_strips(self):
        b, w = F(3, 28), F(8, 27)
        y, _ = physical(b, w)
        self.assertEqual(y, F(5, 6) ** 2)
        (lo, _), (_, hi) = bounds(9, F(5, 6), w * w, bits=120)
        for solver in (both, ordinary):
            a, d = solver(b, w, 8, terms=2048)[0]
            self.assertTrue(
                a < F(half_log(lo, False, 28)) <= F(half_log(hi, True, 28)) < d
            )

    def test_farey(self):
        for z in (F(-4, 11), F(5, 17), F(-3, 5), F(0)):
            for n in (2, 5, 9, 16, 23):
                options = [F(i, j) for j in range(1, n + 1) for i in range(-j, j + 1)]
                lo, hi = farey(z, n)
                self.assertEqual(lo, max(x for x in options if x <= z))
                self.assertEqual(hi, min(x for x in options if x >= z))
        for h in (".1", ".32"):
            p, q = rational_pairs(".44", h, 2**12)
            self.assertLessEqual(physical(*p)[0], physical(*q)[0])
            self.assertLessEqual(p[1], q[1])

    def test_bernstein(self):
        # 2(1-2x)^2, scaled by 2! by the change of basis.
        row = bernstein([2, -8, 8])
        self.assertEqual(row, [4, -4, 4])
        self.assertEqual(split(row), ([4, 0, 0], [0, 0, 4]))
        # -1/(1+x) + 1/(1+x)^2 has its minimum -1/4 at x=1.
        low = global_lower({U: (F(0), -U, U, 0)})
        self.assertTrue(-F(1, 4) - F(1, 10**10) <= low <= -F(1, 4))

    def test_signs(self):
        for kind, sign in (("ghs", "1"), ("chi", "-1")):
            cert = dict(
                objective="m",
                sign=1,
                target=".01",
                epsilon=".0001",
                terms=[(kind, ".1", sign)],
            )
            self.assertRaises(ValueError, build, {"values": [], "p0": ["0", "1"]}, cert)

    def test_global_certificates(self):
        data = json.loads((HERE / "anchor_table.json").read_text(encoding="utf-8"))
        self.assertEqual((data["K"], data["n"], len(data["values"])), ("0.44", 20, 15))
        answer = check_all()
        self.assertTrue(
            F(".698996358040988")
            <= answer["m", 1]
            < answer["m", -1]
            <= F(".836599732501586")
        )
        self.assertTrue(
            F(".933746040313478")
            <= answer["p", 1]
            < F(".9359")
            < F(".9363")
            < answer["p", -1]
            <= F(".936670067796362")
        )

    def test_discrete_witnesses(self):
        tab = json.loads((HERE / "fixed_field_table.json").read_text(encoding="utf-8"))
        pool = json.loads(
            (HERE / "fixed_field_witness.json").read_text(encoding="utf-8")
        )
        requirements = {
            h
            for c in json.loads(
                (HERE / "measure_multipliers.json").read_text(encoding="utf-8")
            )
            for t, h, d in c["terms"]
            if t in ("chi", "ghs")
        }
        fields = set(pool[0]["fields"])
        self.assertTrue(requirements <= fields and len(fields) == 63)
        results = {(w["objective"], w["sign"]): validate(tab, w, fields) for w in pool}
        for i, (key, width) in enumerate((("m", "0.19524567"), ("p", "0.00400614"))):
            self.assertGreater(results[key, -1][i][0] - results[key, 1][i][1], F(width))

    def test_concavity_sign(self):
        # Check the cleared numerator at sample points with nontrivial denominators.
        atoms = [(F(2, 7), (F(1, 4), F(1, 4))), (F(5, 6), (F(3, 4), F(3, 4)))]
        p = upper_polynomial(atoms)
        for y in (F(0), F(1, 100), F(7, 12), F(100)):
            den = U
            for x, _ in atoms:
                den *= (x.numerator + x.denominator * y) ** 3
            g = sum(
                a * (2 * x * x - 3 * x + (1 - 2 * x) * y) / (x + y) ** 3
                for x, (a, b) in atoms
            )
            self.assertEqual(sum(c * y**i for i, c in enumerate(p)), den * g)
        self.assertTrue(check_nonpositive([-4, 4, -4]) > 1)
        self.assertRaises(ValueError, check_nonpositive, [-1, 4, -1])

    def test_exact_moment_separation(self):
        ans = all_witnesses()
        spectral = check_all()
        for i, (key, width, small) in enumerate(
            (("m", ".14898062628", ".137603375"), ("p", ".00321245563", ".002924028"))
        ):
            a, b = ans[key, 1], ans[key, -1]
            self.assertGreater(b[0][i][0] - a[0][i][1], F(width))
            self.assertLess(spectral[key, -1] - spectral[key, 1], F(small))
            self.assertLess(F(small), F(width))
            for _, n, d, c, e, r in (a, b):
                self.assertEqual(d, 3 * n - 2)
                self.assertGreater(c, 0)
                self.assertLess(e, F(1, 10**10))
                self.assertLess(r, F(1, 10**11))


if __name__ == "__main__":
    unittest.main()
