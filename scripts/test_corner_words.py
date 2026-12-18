"""Cross-checks of the word recursions, real intervals and the spectral readout.
These are finite identities and regressions. They cannot prove the infinite limits.
"""

import unittest
from fractions import Fraction as F
from pathlib import Path
import json
from corner_series import reference
from corner_words import Words, crt
from corner_values import saved, verify, parameters, bounds, endpoints, integral, value
from intervals import ln_bounds
from projection_bounds import bounds as tori


class LocalChecks(unittest.TestCase):
    def test_fields(self):
        q = F(3, 5)
        r = reference(q, 11)
        self.assertEqual(Words(q, 3).solve()[0], r)
        for p in [1000003, 9999991]:
            w = Words(q, 3, p)
            self.assertEqual(w.solve()[0], [w.cast(c) for c in r])
        self.assertEqual(crt(q, 2, False)[0], r[:8])

    def test_table(self):
        q, a = saved()
        self.assertEqual(a[:-1], tuple(reference(q, 46)))
        obj = json.loads(
            (
                Path(__file__).resolve().parents[1] / "data" / "corner_words47.json"
            ).read_text(encoding="utf8")
        )
        obj["fields"][-1]["residues"][47] += 1
        self.assertRaises(ValueError, verify, obj)

    def test_extremal(self):
        # Probability mass at xi=-1 makes M=(1-x)/(1+x).
        a = [F(0), F(1), F(-1), F(1)]
        self.assertEqual(parameters(a), (0, -1))
        pair0, pair1 = endpoints(tuple(a))
        self.assertEqual(pair0, pair1)
        x = F(2, 5)
        self.assertEqual(value(pair0[0], x) / value(pair0[1], x), (1 - x) / (1 + x))
        l, u = integral(pair0, x, 75, 112)
        a, b = ln_bounds(1 + x, 150)
        self.assertTrue(l < a < b < u)
        self.assertRaises(ValueError, parameters, [0, 1, 0])

    def test_bounds(self):
        q, a = saved()
        x = F(1, 2)
        z = bounds(q, x, a)
        t = tori(5, q, x)
        rev = bounds(q, x, a, True)
        self.assertEqual(rev["M"], (-z["M"][1], -z["M"][0]))
        for k in ("p", "M"):
            l, h = z[k]
            self.assertTrue(t[k][0] <= l <= h <= t[k][1])
            self.assertTrue(z["simple_" + k][0] < l < h < z["simple_" + k][1])

    def test_uniform_active(self):
        q = F(3, 5)
        a = crt(q, 5, False)[0]
        self.assertEqual(a, reference(q, 19))
        x = F(1, 2)
        z = bounds(q, x, a)
        from corner_perron import certificate

        p, m, *_ = certificate(85, q, F(4, 5), x, 6, 25, 6, 1460)
        for name, witness in (("p", p), ("M", m)):
            self.assertLess(z[name][0], witness.l)
            self.assertLess(witness.h, z[name][1])

    def test_both_fields(self):
        q, a = saved()
        for x in (F(1, 2), F(9, 10)):
            z = bounds(q, x, a, terms=540 if x > F(1, 2) else 0)
            t = tori(7, q, x)
            for name in ("p", "M"):
                self.assertLess(t[name][0], z[name][0])
                self.assertLess(z[name][1], t[name][1])


if __name__ == "__main__":
    unittest.main()
