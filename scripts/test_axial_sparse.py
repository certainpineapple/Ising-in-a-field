import unittest
from fractions import Fraction as F
from axial_sparse import chain, bond_table, spin_sum, plane
from axial_disk import endpoint, coeff_y, exp_zero
from two_temperatures import add, scale, mul, inv, root


class ExcitationTests(unittest.TestCase):
    cases = ((F(-1, 5), F(427, 2704)), (F(1, 5), F(2277, 2704)))

    def test_rectangles(self):
        for z, Y in self.cases:
            m, v = chain(z, Y)
            u = F(2, 11)
            for w, h in ((3, 2), (2, 3), (3, 3)):
                table = bond_table(w, h, m, 2 * w * h - w - h)
                self.assertEqual(
                    sum(a * u**j * v**k for (j, k), a in table.items()),
                    spin_sum(w, h, u, v, m),
                )
            self.assertEqual((1 + v - m * (1 - v)) / (1 + v + m * (1 - v)), z)

    def test_two_vertical_bonds(self):
        for z, Y in self.cases:
            m, v = chain(z, Y)
            c = 1 - m * m
            g = plane(m, 5)
            self.assertEqual(g[1, 0], m * m)
            self.assertEqual(g[2, 0], m * m * c - m**4 / 2)
            for j in (1, 2, 3):
                self.assertEqual(g[2, j], 4 * m * m * c + (c * c if j % 2 == 0 else 0))
                self.assertNotIn((1, j), g)

    def test_hot_cylinder_against_exact_bond_sums(self):
        for b, Y in self.cases:
            s = [b, F(1), F(0)]
            one = [F(1), F(0), F(0)]

            def sub(a, c):
                return add(a, scale(c, -1))

            def sq(a):
                return mul(a, a)

            def div(a, c):
                return mul(a, inv(c))

            def deriv(a):
                return [a[1], 2 * a[2], F(0)]

            D = root(add(sq(sub(one, s)), scale(s, 4 * Y)))
            m = div(sub(one, s), D)
            c = sub(one, sq(m))
            v = div(sub(add(one, s), D), add(add(one, s), D))
            top = scale(add(add(one, s), D), F(1, 2))
            g1 = sq(m)
            g2 = sub(
                add(
                    mul(mul(g1, c), div(add(one, scale(v, 3)), sub(one, v))),
                    div(sq(mul(c, v)), sub(one, sq(v))),
                ),
                scale(sq(g1), F(1, 2)),
            )
            q = root(coeff_y(b, s))
            u = div(sub(one, q), add(one, q))
            exp = exp_zero(scale(add(mul(g1, u), mul(g2, sq(u))), 2))
            R = div(mul(sq(top), exp), mul(sq(add(one, u)), sub(one, sq(s))))
            M = sub(m, scale(mul(s, add(mul(deriv(g1), u), mul(deriv(g2), sq(u)))), 2))
            self.assertEqual(endpoint(b, Y, 2, True), (b, M, R))

    def test_single_cold_run(self):
        for b, Y in self.cases:
            s = [-b, F(1)]
            y = coeff_y(b, s)
            f1 = y[1] * (-b) * Y / (1 + b * Y)
            a, M, R = endpoint(b, Y, 1, False)
            self.assertEqual(M[1], -2 * f1 / (1 + b * Y))
            self.assertEqual(R[1], 2 * f1 / (1 - b * b) - 2 * b / (1 - b * b) ** 2)


if __name__ == "__main__":
    unittest.main()
