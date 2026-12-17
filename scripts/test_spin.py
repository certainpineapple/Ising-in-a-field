"""Checks of the commutator cost and fixed-field pole bounds."""

from math import gcd
import unittest

import numpy as np

import spin_cost as sc
from spin_jet import verify


class SpinTests(unittest.TestCase):
    def test_cost(self):
        self.assertTrue(sc.check_table())
        self.assertEqual(sc.lie_search(11, 11), 50)
        for k in range(1, 32):
            for ell in range(k % 2 or 2, 36, 2):
                self.assertEqual(sc.cost(k, ell), sc.cap(k, ell))

    def test_modular(self):
        table = sc.load_mod()
        self.assertEqual(sc.validate(table), (205, 205, 10))
        for b, m in sc.to_mod(sc.read(), sc.P).items():
            self.assertTrue(np.array_equal(m, table[b]))
        self.assertEqual([sc.degree(80, j) for j in range(1, 4)], [1386, 2796, 3870])
        self.assertEqual(
            sum(e * (len(sc.cyclo(q)) - 1) for q, e in sc.orders(80).items()), 14486
        )

    def test_odd_amplitudes(self):
        for p, g in [(65521, 17), (1009, 11)]:
            for q in (3, 5, 7, 9):
                if (p - 1) % q == 0:
                    for j in range(1, q // 2 + 1):
                        if gcd(j, q) == 1:
                            with self.subTest(p=p, q=q, j=j):
                                a = verify(q, p, g, j)
                                self.assertEqual(set(a), set(range(1, q, 2)))


if __name__ == "__main__":
    unittest.main()
