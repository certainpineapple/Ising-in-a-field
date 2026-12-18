"""Cross-check the moment columns and the path certificate verifier."""

import json
import unittest
from fractions import Fraction as F
from check_walks import WITNESSES, ARC, POINTS
from matching_moments import (
    columns,
    local_columns,
    check_data,
    rayleigh,
    check_trig,
    moments,
)
from walk_gap import automaton, threshold, read_cert, simple, canonical


class Walks(unittest.TestCase):
    def test_matching(self):
        m, star = columns()
        self.assertTrue(check_data(m))
        self.assertFalse(check_data([1, 6] + m[2:]))
        self.assertEqual(local_columns(9), (m[:10], star[:10]))
        self.assertEqual(local_columns(2), ([1, 4, 28], [0, 0, 4]))
        self.assertTrue(
            all(0 <= 16 * star[i] <= m[i + 1] for i in range(1, len(m) - 1))
        )
        k, r = rayleigh(m, F("3.3492264066863159"))
        self.assertTrue(k == 22 and r < 0)
        self.assertIsNone(rayleigh(m, F("3.3492264066863160")))

    def test_moment_sources(self):
        for q in POINTS:
            self.assertEqual(check_trig(q), moments(q))

    def test_states(self):
        self.assertEqual(automaton(1), ((0, 0, 0),))
        self.assertFalse(simple([0, 1, 2, 3]))
        self.assertTrue(simple([0, 1, 2]))
        self.assertEqual(canonical([0, 1, 2]), canonical([1, 0, 3]))
        self.assertEqual(threshold(0, 1, [F(1, 2)]), F(7, 2))
        self.assertRaises(ValueError, threshold, F(1, 2), 1, [F(1)])
        self.assertRaises(ValueError, threshold, F(1, 5), 1, [0])
        self.assertRaises(ValueError, threshold, F(1, 5), 1, [1, 2])

    def test_witnesses(self):
        cert = json.loads(WITNESSES.read_text(encoding="utf8"))
        r = read_cert(cert)
        self.assertEqual(len(automaton(9)), 248)
        self.assertEqual(len(automaton(13)), 6314)
        self.assertLessEqual(r[1], F("3.35573514523225"))
        for q, b in ARC.items():
            self.assertTrue(0 < r[q] <= F(b) < 1)
        cert["rows"][0]["w"][0] = 0
        self.assertRaises(ValueError, read_cert, cert)
        cert["rows"] = [cert["rows"][-1]] * 2
        self.assertRaises(ValueError, read_cert, cert)
        cert["unit"] = -1
        self.assertRaises(ValueError, read_cert, cert)


if __name__ == "__main__":
    unittest.main()
