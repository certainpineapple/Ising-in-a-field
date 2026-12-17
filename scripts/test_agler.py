"""Exact small-graph tests of the shared-color identities and return series."""

import unittest
from itertools import combinations, permutations, product
from fractions import Fraction as F
from functools import lru_cache
from agler_walk import Walk, foata, unfoata, square_moments, exact
from agler_sets import Pinned


def graph(n, edges):
    g = {v: [] for v in range(n)}
    for v, w in edges:
        g[v].append(w)
        g[w].append(v)
    return g


def cases():
    return [
        (graph(1, []), 6),
        (graph(3, list(combinations(range(3), 2))), 9),
        (graph(3, [(0, 1), (0, 1), (1, 2), (0, 2)]), 7),
        (graph(4, [(i, (i + 1) % 4) for i in range(4)]), 10),
        (graph(4, list(combinations(range(4), 2))), 6),
    ]


def groups(others):
    if len(others) <= 1:
        yield tuple((v,) for v in others), F(1)
    elif len(others) == 2:
        yield (others,), F(1, 3)
        yield tuple((v,) for v in others), F(2, 3)
    else:
        if len(others) != 3:
            raise ValueError("degree exceeds four")
        for i, v in enumerate(others):
            yield ((v,), others[:i] + others[i + 1 :]), F(1, 3)


def pinned_values(g, q, z, D, live, passive):
    remaining = tuple(v for v in g if v not in D)
    A, B = [], []
    for colors in product((0, 1), repeat=len(passive)):
        a = b = 0
        for word in product((0, 1), repeat=len(remaining)):
            t = dict(zip(remaining, word))
            n = sum(t[i] != t[j] for i in t for j in g[i] if j in t and i < j)
            n += sum(t[j] != bit for block, bit in zip(passive, colors) for j in block)
            p = q**n
            for i in t:
                if t[i]:
                    p *= z[i]
            a += p * q ** sum(t[i] for i in live)
            b += p * q ** sum(1 - t[i] for i in live)
        A.append(a)
        B.append(b)
    return A, B


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def check_kernel(g, q, z, w):
    @lru_cache(None)
    def tree(D, live, passive):
        A, B = pinned_values(g, q, z, D, live, passive)
        C, E = pinned_values(g, q, w, D, live, passive)
        lhs = dot(A, C) - dot(B, E)
        rhs = 0
        weights = [0] * len(g)
        for i, v in enumerate(live):
            for blocks, p in groups(live[:i] + live[i + 1 :]):
                allblocks = passive + blocks
                hits = [block.count(v) for block in allblocks]
                for flags in product(*[(0, 1) if h else (0,) for h in hits]):
                    nxt = [u for u in g[v] if u not in D]
                    more = []
                    c2 = (1 - q * q) * p / 2 ** len(blocks)
                    for h, merge, block in zip(hits, flags, allblocks, strict=True):
                        t = tuple(u for u in block if u != v)
                        if merge:
                            c2 *= 1 - q ** (2 * h)
                            nxt.extend(t)
                        else:
                            c2 *= q ** (2 * h)
                            more.append(t)
                    ca, cb, cc, ce, rsub, sub = tree(
                        D | {v}, tuple(sorted(nxt)), tuple(more)
                    )
                    rhs += c2 * (rsub + (1 - z[v] * w[v]) * dot(cb, ce))
                    weights[v] += c2 * dot(cb, ca[::-1])
                    for j, b in enumerate(sub):
                        weights[j] += c2 * z[v] * b
        if lhs != rhs:
            raise ArithmeticError((D, live, passive, lhs, rhs))
        return A, B, C, E, rhs, tuple(weights)

    A, B, _, _, _, weights = tree(frozenset([0]), tuple(g[0]), ())
    Z = A[0] + z[0] * B[0]
    totals = [0] * len(g)
    mean = [0] * len(g)
    norm = 0
    for t in product((0, 1), repeat=len(g)):
        a = q ** sum(t[v] != t[u] for v in g for u in g[v] if v < u)
        for i, b in enumerate(t):
            if b:
                a *= z[i]
        norm += a
        for i, b in enumerate(t):
            mean[i] += (1 - 2 * b) * a
            totals[i] += (1 - 2 * b) * (1 - 2 * t[0]) * a
    if norm != Z:
        raise ArithmeticError((norm, Z))
    U = [(Z * a - mean[0] * mean[i]) / Z**2 for i, a in enumerate(totals)]
    for i in g:
        target = 4 * z[0] * (z[i] * weights[i] if i else A[0] * B[0]) / Z**2
        if U[i] != target:
            raise ArithmeticError((g, i, U[i], target))
    tree.cache_clear()
    return U, mean[0] / Z


class SharedTest(unittest.TestCase):
    def test_foata(self):
        for n in range(1, 7):
            for p in permutations(range(n)):
                for i in range(n):
                    self.assertEqual(unfoata(*foata(p, i)), (p, i))

    def test_exact(self):
        q = F(3, 5)
        for g, n in cases():
            for a in [None, [F(2 * j - 3, 7) for j in g]]:
                ref = exact(g, q, 0, n, a)
                for calc in [Walk, Pinned]:
                    obj = calc(q, g.__getitem__, 0, activities=a)
                    self.assertEqual(obj.moments(n), ref)
                    obj.clear()

    def test_plane(self):
        q = F(3, 5)
        self.assertEqual(Walk(q).moments(3), square_moments(q, 3))
        self.assertEqual(Pinned(q).moments(8), square_moments(q, 8))

    def test_agler_identity_and_covariance(self):
        q = F(2, 3)
        for g, _ in cases() + [
            (graph(5, [(0, i) for i in range(1, 5)] + [(1, 2), (2, 3), (3, 4)]), 0)
        ]:
            z = [F(3 + i, 5) for i in g]
            w = [F(2 * i - 1, 7) for i in g]
            check_kernel(g, q, z, w)
            x = F(2, 5)
            U, M = check_kernel(g, q, [x] * len(g), w)

            def t(j):
                return (1 - q ** (2 * j)) / (1 - x * x * q ** (2 * j))

            reached = {0}
            for r in range(1, len(g) + 1):
                self.assertLessEqual(
                    sum(U[i] for i in g if i not in reached),
                    4 * x * x * M * t(4) * (x * t(3)) ** (r - 1) / (1 - x * x),
                )
                reached = reached.union(*(set(g[i]) for i in reached))


if __name__ == "__main__":
    unittest.main()
