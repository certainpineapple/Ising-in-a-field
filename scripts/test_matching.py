"""Small-graph comparisons of tensors, spins and matching polynomials."""

import unittest
from fractions import Fraction as F
from itertools import product, combinations
from matching_turn import tensor, spins, sweep, box, root
from check_matching import matching, compare


class Edge(unittest.TestCase):
    def test_tensor(self):
        for n, e in [box(2, 3), box(2, 2), (4, [(0, 1), (1, 2), (2, 0), (0, 3)])]:
            for t in (F(1, 60), F(3, 5)):
                self.assertEqual(tensor(n, e, [t] * n), spins(n, e, t))
            a = compare(n, e, F(1, 60), list(reversed(range(n))))
            self.assertIn("strict", a["steps"])

    def test_mixed(self):
        t = F(1, 60)
        n, e = box(2, 2)
        for u in product([F(0), t], repeat=n):
            c = tensor(n, e, u)
            l, h = root(c)
            for i, s in enumerate(u):
                if s:
                    continue
                new = tensor(n, e, u[:i] + (t,) + u[i + 1 :])
                r = root(new)
                self.assertTrue(c == new or r[0] > h)
        a = sweep(2, [(0, 1)], t)
        self.assertEqual(a[0], a[-1])

    def test_all_four_vertices(self):
        edges = list(combinations(range(4), 2))
        for flags in product([0, 1], repeat=6):
            e = [p for p, enabled in zip(edges, flags) if enabled]
            self.assertEqual(tensor(4, e, [F(0)] * 4), matching(4, e))
            self.assertEqual(tensor(4, e, [F(2, 7)] * 4), spins(4, e, F(2, 7)))
        self.assertEqual(root([0, 0, 0, 0, 1])[0], 0)

    def test_repeated_root(self):
        lo, hi = root([1, 0, -2, 0, 1])
        self.assertTrue(lo <= 1 <= hi)
        self.assertLess(hi - lo, F(1, 10**18))
        self.assertRaises(ValueError, sweep, 2, [(0, 1)], F(1, 60), [0, 0])


if __name__ == "__main__":
    unittest.main()
