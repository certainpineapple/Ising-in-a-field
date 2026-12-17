"""Small calculations from scratch and failure modes of the integer lift."""

from fractions import Fraction as F
from math import prod
from unittest.mock import patch
import unittest

from corner_sweep import Sweep, enumerate_box
from inverse_generate import generate
from inverse_bounds import bounds
from pressure_inverse import load_table, series_table
from rebuild_polynomials import (
    cap,
    degree,
    denominators,
    fields,
    interpolate,
    pressure,
    reconstruct,
    sample,
)


def no_table():
    return patch("pathlib.Path.read_text", side_effect=AssertionError("reference file"))


class Polynomials(unittest.TestCase):
    def test_sweep_and_words(self):
        n = 5
        with no_table():
            sweep = generate(n)
            samples = [sample((n, p, i)) for p in fields(n) for i in denominators(n)]
            B = reconstruct(n, samples)
            d = pressure(B)
            interval = bounds(F(9, 10), F(1, 3), n, table=B)["M"]
        self.assertEqual(B, sweep)
        self.assertEqual(B, load_table()[: n + 1])
        self.assertEqual(d, series_table()[: n + 1])
        lo, hi = bounds(F(9, 10), F(1, 3))["M"]
        self.assertTrue(max(interval[0], lo) <= min(interval[1], hi))
        last = fields(n)[-1]
        # A constant perturbation of B_5 in the check field passes the degree test.
        for r in samples:
            if r["prime"] != last:
                continue
            y = pow(r["denominator"] ** 2, -1, last)
            r["values"][n] = (r["values"][n] + n * pow(y * (1 - y), n, last)) % last
        with self.assertRaisesRegex(ArithmeticError, "extra prime"):
            reconstruct(n, samples)

    def test_sweep_large_prime(self):
        y = F(5, 7)
        weights = [[2, 3, 0], [-1, 2, 4], [0, 1, 1]]
        sw = Sweep(y, 4, fields(13)[0])
        expected = enumerate_box(weights, y, 8)
        self.assertEqual(sw.solve(weights), [sw.cast(x) for x in expected])

    def test_general_integer_interpolation(self):
        xs = [-5, -2, 0, 7, 8]
        ys = [-1 + 2 * x - 3 * x * x + 5 * x**4 for x in xs]
        self.assertEqual(interpolate(xs, ys), [-1, 2, -3, 0, 5])
        self.assertEqual(interpolate(xs, ys, 17), [16, 2, 14, 0, 5])
        with self.assertRaises(ArithmeticError):
            interpolate([0, 2], [0, 1])

    def test_range(self):
        for n in (1, 2, 7, 13, 46):
            ps = fields(n)
            self.assertEqual(len(ps), len(set(ps)))
            self.assertGreater(prod(ps[:-1]), 2 * cap(n))
            self.assertLessEqual(prod(ps[:-2]), 2 * cap(n))
            self.assertGreater(min(ps), max(denominators(n)) ** 2)
        for n, b in enumerate(load_table()[1:], 1):
            self.assertLessEqual(len(b), degree(n) + 1)
            self.assertTrue(all(abs(i) <= cap(n) for i in b))


if __name__ == "__main__":
    unittest.main()
