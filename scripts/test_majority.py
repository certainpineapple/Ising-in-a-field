"""Independent finite spin sums, Taylor coefficients and interval comparisons."""

from fractions import Fraction as F
from math import prod, comb
from itertools import product, combinations
from functools import lru_cache
import unittest

from majority import enclose, distribution, beta
from chain_anchor import solve
from contour_response import solve as contour
from response_positive import certify
from pressure_inverse import add, times
from matching_moments import check_trig


def subsets(v):
    for i in range(len(v) + 1):
        yield from map(frozenset, combinations(v, i))


def edge_graphs():
    a, b, c = F(1, 3), F(3, 5), F(7, 8)
    yield 1, ()
    yield 2, ((0, 1, a), (0, 1, b))
    yield 3, ((0, 1, a), (0, 2, b), (1, 2, c))
    yield 4, ((0, 1, c), (1, 2, b), (2, 3, F(1)), (3, 0, a), (0, 2, c))
    yield 4, ((1, 2, a), (2, 3, b))


def factors(edges, D):
    return tuple(e for e in edges if e[0] in D and e[1] in D)


def connected(A, D):
    seen = {min(D)}
    for _ in D:
        for i, j, _ in A:
            if i in seen or j in seen:
                seen.update([i, j])
    return seen == D


@lru_cache(None)
def T(D, edges, i, j):
    # Enumerate all connected spanning edge sets, keeping parallel edges distinct.
    total = F(0)
    for choose in product((0, 1), repeat=len(edges)):
        A = [e for e, k in zip(edges, choose) if k]
        if not connected(A, D):
            continue
        for values in product((-1, 1), repeat=len(D)):
            s = dict(zip(D, values))
            total += s[i] * s[j] * prod(q ** (-s[a] * s[b]) - 1 for a, b, q in A)
    return total / 2 ** len(D)


def spins(V, edges, t):
    # Direct spin weights with the edge normalization divided out.
    weights = []
    for values in product((-1, 1), repeat=len(V)):
        s = dict(zip(V, values))
        w = prod((1 + t * v) / 2 for v in values) * prod(
            q for a, b, q in edges if s[a] != s[b]
        )
        weights.append((s, w))
    Z = sum(w for _, w in weights)

    def mean(*idx):
        return sum(w * prod(s[i] for i in idx) for s, w in weights) / Z

    return Z, mean


def components(n, edges, t):
    V = frozenset(range(n))
    x = 1 - t * t
    Z, mean = spins(V, edges, t)
    sub = {}
    for D in subsets(V):
        if D:
            P, g = spins(V - D, factors(edges, V - D), t)
            factor = (
                2
                * (x / 2) ** len(D)
                * (P / Z) ** 2
                * prod(q for i, j, q in edges if i in D or j in D)
            )
            sub[D] = factor, g

    def W(i, j, exclude=None):
        for D, (factor, g) in sub.items():
            if i in D and j in D and exclude not in D:
                a = T(D, factors(edges, D), i, j)
                if a < 0:
                    raise ArithmeticError("negative T")
                yield factor * a * (1 if exclude is None else g(exclude) / t)

    for i in V:
        for j in V:
            yield mean(i, j) - mean(i) * mean(j), sum(W(i, j))
        for a, b, q in edges:
            yield (
                (mean(i, a, b) - mean(i) * mean(a, b)) / t,
                sum(W(i, a, b)) + sum(W(i, b, a)),
            )
    for k, (a, b, q) in enumerate(edges):
        z, _ = spins(V, edges[:k] + edges[k + 1 :], t)
        yield z / Z, 1 + (1 / q - 1) * (1 - mean(a, b)) / 2


def mul(a, b):
    return times(a, b)[:7]


def series_div(a, b):
    if b[0] != 1:
        raise ArithmeticError("denominator")
    c = []
    for i in range(7):
        c.append(
            (a[i] if i < len(a) else 0)
            - sum(b[k] * c[i - k] for k in range(1, min(i + 1, len(b))))
        )
    return c


def bond_sum(edges, markers):
    # Average the product of edge factors under independent spins, canceling
    # one factor t when the number of markers is odd. Expand t^2 as 1-x.
    d = [F(0)] * 7
    for bits in product((0, 1), repeat=len(edges)):
        odd = set()
        for i in markers:
            odd.symmetric_difference_update([i])
        w = F(1)
        for (i, j, q), k in zip(edges, bits):
            if k:
                odd.symmetric_difference_update([i, j])
            w *= (1 + (-1) ** k * q) / 2
        r = len(odd) // 2
        for i in range(r + 1):
            d[i] += w * comb(r, i) * (-1) ** i
    return d


class Majority(unittest.TestCase):
    def test_components(self):
        for n, edges in edge_graphs():
            for t in (F(1, 3), F(5, 7)):
                for a, b in components(n, edges, t):
                    self.assertEqual(a, b)

    def test_six_orders(self):
        for n, edges in edge_graphs():
            z = bond_sum(edges, ())

            @lru_cache(None)
            def avg(*idx):
                return series_div(bond_sum(edges, idx), z)

            def check(series):
                self.assertTrue(all(x >= 0 for x in series))

            for i in range(n):
                check(avg(i))
                total = [0] * 7
                for j in range(n):
                    u = add(avg(i, j), mul([1, -1], mul(avg(i), avg(j))), -1)
                    check(u)
                    total = add(total, u)
                    check(add([1], avg(i, j), -1))
                for k in range(1, 7):
                    self.assertEqual(
                        total[k], (2 * k - 1) * avg(i)[k - 1] - 2 * k * avg(i)[k]
                    )
            for a, b, _ in edges:
                summed = [0] * 7
                for i in range(n):
                    deriv = add(avg(i, a, b), mul(avg(i), avg(a, b)), -1)
                    check(deriv)
                    summed = add(summed, deriv)
                for k in range(1, 7):
                    self.assertEqual(summed[k], -2 * k * avg(a, b)[k])
            V = frozenset(range(n))
            for D in subsets(V):
                ratio = series_div(bond_sum(factors(edges, V - D), ()), z)
                check(ratio)
                check(series_div([k * v for k, v in enumerate(ratio)], ratio))

    def test_integrated_monomials(self):
        # Compare the derivative of the closed form to the binomial integrand.
        for s in range(1, 14):
            for r in range(s):
                p = [
                    F(comb(s, k), 2 * s * comb(s - 1, r)) if k > r else F(0)
                    for k in range(s + 1)
                ]
                deriv = [i * a for i, a in enumerate(p) if i]
                self.assertEqual(p[0], 0)
                ans = add(times([1, 1], deriv), p, -s)
                self.assertEqual(ans, [F(int(i == r), 2) for i in range(s + 1)])

    def test_kernels(self):
        for t in (F(0), F(1, 5), F(5, 8), F(1)):
            w = (1 + t) / 2
            g = 0
            for m in range(1, 20):
                n = 2 * m - 1
                g += t * beta(m - 1) * (1 - t * t) ** (m - 1)
                self.assertEqual(
                    g,
                    2
                    * sum(
                        comb(n, k) * w**k * (1 - w) ** (n - k) for k in range(m, n + 1)
                    )
                    - 1,
                )

    def test_weights_and_order(self):
        old = None
        for q in map(F, ["9/10", "29/50", "1/2", "2/5", "1/4"]):
            p, r = distribution(q)
            d = [w / beta(i) for i, w in enumerate(check_trig(q))]
            self.assertEqual(r, d[-1])
            self.assertEqual(p, [a - b for a, b in zip(d, d[1:])])
            if old is not None:
                self.assertTrue(all(a > b for a, b in zip(d[1:], old[1:])))
            old = d
            for k, a in enumerate(p):
                self.assertGreaterEqual(
                    a,
                    q**4
                    * ((1 - q**4) / 2) ** k
                    / ((2 * k + 1) * beta(k) * prod(range(1, k + 1))),
                )

    def test_intervals(self):
        for q in (F(1, 4), F(1, 5)):
            for y in (F(1), F(999999, 1000000), F(1, 3)):
                a = solve(q, y)
                c = contour(q, y)
                b = enclose(q, y)
                for k in a:
                    pairs = [a[k], c[k]] + ([b[k]] if k in b else [])
                    self.assertLessEqual(
                        max(x for x, _ in pairs), min(x for _, x in pairs)
                    )
        for q in (F(1, 4), F(1, 2), F(9, 10)):
            a = enclose(q, F(2, 3), 10)
            b = enclose(q, F(2, 3), 30)
            for k in a:
                self.assertLessEqual(a[k][0], b[k][0])
                self.assertGreaterEqual(a[k][1], b[k][1])
        self.assertEqual(enclose(F(3, 4), 1)["M"], (0, 0))
        self.assertRaises(ValueError, enclose, F(3, 4), 0)
        self.assertRaises(ValueError, solve, F(1, 3), F(1, 2))

    def test_bad_witness(self):
        self.assertRaises(
            ValueError,
            certify,
            dict(unit=1, rows=[dict(q="29/50", memory=9, w=[0] * 248)]),
        )


if __name__ == "__main__":
    unittest.main()
