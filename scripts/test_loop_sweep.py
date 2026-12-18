"""Loop-coordinate substitution, numerator dimensions and compressed sweeps."""

import unittest
from fractions import Fraction as F
import loop_sweep as sweep
from loop_bridge import bridge
import numerator_freedom as count


class LoopTest(unittest.TestCase):
    def test_substitution(self):
        self.assertEqual(sum(bridge(x) for x in (2, 3, 7, 43, 127)), 450)

    def test_linear_dimensions(self):
        self.assertEqual(count.left(8)[:3], (115, 51, -1))
        self.assertEqual(
            [count.dim(b) for b in range(2, 10)], [0, 0, 5, 32, 127, 354, 914, 2089]
        )
        self.assertEqual(
            [count.dim(8, 2, 2), count.dim(8, 2, 9, ext=True), count.bound(8)],
            [781, 473, 413],
        )
        self.assertEqual(count.vanish(8, 2, 9), [13, 8, 6, 3, 3, 2, 1])
        for b in range(2, 13):
            self.assertLessEqual(count.bound(b), count.dim(b, 2, b + 1, ext=True))

    def test_reduced_box(self):
        expected = [
            (5, 0, 0, 0),
            (32, 13, 0, 0),
            (127, 83, 23, 19),
            (354, 275, 128, 106),
            (914, 781, 473, 413),
            (2089, 1882, 1314, 1171),
        ]
        for b, row in enumerate(expected, 4):
            c, d, sign, L = count.left(b)
            totals = []
            for u, v in [(0, 0), (2, 2), (2, b + 1)]:
                # Enumerate reflection orbits, using the unshifted area condition
                # on the unreversed coordinate and then on the reflected one.
                pairs = set()
                for j in range(b, d - v - b + 1):
                    for i in range(L[j + v], c - u - L[d - j] + 1):
                        point = (i, j)
                        dual = (c - u - i, d - v - j)
                        for a, z in (point, dual):
                            self.assertLessEqual(a + u, (b - 1) * (z - 1))
                        if point != dual or -sign * (-1) ** (u + v) == 1:
                            pairs.add(min(point, dual))
                self.assertEqual(len(pairs), count.dim(b, u, v, ext=True))
                self.assertEqual(len(pairs), count.dim(b, u, v))
                totals.append(len(pairs))
            self.assertEqual(tuple(totals + [count.bound(b)]), row)

    def test_sweeps(self):
        for n in range(2, 27):
            self.assertEqual(sweep.degree(n), n * n // 2)
        for correct in (True, False):
            sweep.verify(4, r=F(2, 5), c=F(1, 2), p=0, correct=correct)
            sweep.verify(5, r=2, c=3, p=65521, correct=correct)
        sweep.verify(5, r=7, c=0)


if __name__ == "__main__":
    unittest.main()
