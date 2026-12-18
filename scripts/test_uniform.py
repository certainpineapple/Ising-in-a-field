"""Exact checks for the field filters, table, and corner contraction."""
from fractions import Fraction as F
from unittest import TestCase

import bernstein_law as law
import corner_sweep as cs
import critical_signs as signs
import field_filter as ff
import local_table as lt
from pressure_inverse import series_table, load_table, evalpoly


class UniformTest(TestCase):
    def test_table(self):
        rows = law.from_pressure(series_table())
        self.assertEqual(rows, law.from_inverse(load_table()))
        self.assertEqual(lt.critical_index(46), 107)
        u = lt.gamma(rows[46])[107]
        self.assertLess(F('0.99634862')**30, 46*u**30)
        self.assertGreater(F('0.99634864')**30, 46*u**30)

    def test_tail_signs(self):
        for k, z in [(2, '0.06894'), (4, '0.06760'), (6, '0.06710')]:
            self.assertGreater(signs.verify(k=k)[1], F(z))

    def test_filter(self):
        for a,b,m,n in [(2,5,116,10862902205952), (3,5,104,365057305600)]:
            q = F(a,b)
            n0, m0, _, e = ff.sufficient(q, 32)
            self.assertEqual((m0, n0), (m,n))
            self.assertLessEqual(e, F(1, 2**32))
            poly = ff.filtered(q, 6, 3, F(1,4))
            z = ff.zero_m(q, 40)[0]
            self.assertEqual(ff.evaluate(poly, 1, z)['M'], z)
            self.assertEqual(ff.evaluate(poly, 0, z)['M'], 1)
            for j in (1,2):
                self.assertEqual(poly[j], -2*evalpoly(series_table()[j], q*q))

    def test_correction(self):
        y = F(2,5)
        for rows in ([[1,1,1],[1,1,1]], [[2,0,-1],[3,2,0],[1,1,2]]):
            for t in range(1,4):
                self.assertEqual(cs.Sweep(y,t).solve(rows),cs.enumerate_box(rows,y,2*t))

    def test_log_derivative(self):
        y = F(3,7)
        t = 3
        ratio = cs.Sweep(y,t).ratio(*cs.step_box(t))
        d = [0]
        for j in range(1,2*t):
            d.append(j*ratio[j] - sum(d[i]*ratio[j-i] for i in range(1,j)))
            self.assertEqual(d[j], evalpoly(series_table()[j],y))
