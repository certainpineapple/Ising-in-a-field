"""Finite checks for crossover: tree levels, exact stencils, and the zero-field constant."""

import itertools
from math import factorial
import sympy as sp
from mpmath import mp


def check_tree(points, length=8):
    k = len(points)
    edges = sorted(
        (1 + max(abs(a - b) for a, b in zip(points[i], points[j])), i, j)
        for i, j in itertools.combinations(range(k), 2)
    )

    # Independent component construction by graph search
    def clusters(graph, t):
        free = set(range(k))
        groups = set()
        while free:
            stack = [free.pop()]
            group = set(stack)
            while stack:
                root = stack.pop()
                for w, i, j in graph:
                    if w <= t and root in (i, j):
                        v = i + j - root
                        if v in free:
                            free.remove(v)
                            group.add(v)
                            stack.append(v)
            groups.add(frozenset(group))
        return groups

    # Prim with ties resolved by the ordering of edges.
    visited = {0}
    tree = []
    while len(visited) < k:
        w, i, j = next(e for e in edges if (e[1] in visited) != (e[2] in visited))
        tree.append((w, i, j))
        visited.update([i, j])
    t = length // 2
    levels = []
    while t:
        groups = clusters(edges, t)
        assert groups == clusters(tree, t)
        q = sum(len(C) for C in groups if len(C) > 1)
        b = sum(len(C) == 2 for C in groups)
        assert 2 * (k - len(groups)) - q == sum(max(len(C) - 2, 0) for C in groups)
        assert 2 * (k - len(groups)) - q + b >= int(len(groups) < k)
        levels.append(groups)
        t //= 2
    for w, i, j in edges:
        d = min([length] + [v for v, a, b in edges if len({i, j, a, b}) == 3])
        h = sum(frozenset([i, j]) in g for g in levels)
        assert min(w, d) * (1 << h) <= 2 * d


def check_differences(q):
    T = sp.Symbol("T")
    A = sp.Matrix(q, q, lambda r, l: l**r).inv()
    for j in range(1, q):
        P = sum(A[l, j] * factorial(j) * T**l for l in range(q))
        B, R = sp.div(P.subs(T, T**2) - 2**j * P, (T - 1) ** q, T)
        assert R == 0 and sp.degree(B, T) <= q - 2


def background():
    # Perform one angular integration exactly, then integrate the other.
    mp.dps = 65
    kc = mp.asinh(1) / 2
    pc = mp.log(2) / 2 + 2 * mp.catalan / mp.pi
    c = 2 * (1 + mp.log(2)) / mp.pi - 1
    for sign in [-1, 1]:
        t = sign * mp.mpf("1e-11")
        s = mp.sinh(2 * (kc + t))
        f = lambda x: mp.acosh(s + 1 / s - mp.cos(x))
        v = mp.log(2 * s) / 2 + mp.quad(
            f, [0, abs(t), mp.sqrt(abs(t)), mp.mpf("0.01"), mp.pi]
        ) / (2 * mp.pi)
        est = (v - pc - mp.sqrt(2) * t) / t**2 + 4 / mp.pi * mp.log(abs(t))
        assert abs(est - c) < mp.mpf("1e-8")
        print(sign, mp.nstr(est, 14), "target", mp.nstr(c, 14))


if __name__ == "__main__":
    grid = [(0, 0), (0, 1), (1, 2), (2, 1), (4, 4), (9, 3), (10, 3)]
    for rest in itertools.product(grid, repeat=4):
        check_tree([grid[0], *rest])
    for q in range(3, 13):
        check_differences(q)
    print("tree tuples", len(grid) ** 4, "exact differences", sum(range(2, 12)))
    background()
