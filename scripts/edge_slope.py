"""Independent first derivative of the diagonal pressure threshold at Y=3/5.
Exact rational arithmetic. Does not read the algebraic numerators or projected tables.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from functools import lru_cache


def powerset(A):
    for k in range(len(A) + 1):
        for I in combinations(A, k):
            yield frozenset(I)


def multiply(A, B):
    z = defaultdict(F)
    for i, c in A.items():
        for k, v in B.items():
            z[i | k] += c * v
    return z


def blocks(y):
    g = 1 - y

    @lru_cache(None)
    def raw(J):
        z = {frozenset(): F(1)}
        for i in J:
            for h in (i, i + 1):
                z = multiply(z, {frozenset(): y, frozenset([h]): g})
        return z

    @lru_cache(None)
    def lead(I):
        z = {frozenset(): F(1)}
        for i in I:
            a = dict(raw(frozenset([i])))
            a.pop(frozenset())
            z = multiply(z, a)
        return z

    def first(I):
        out = defaultdict(F)
        for J in powerset(I):
            e = sum(
                (y + g * (i in J)) * (y + g * (i + 1 in J)) - y * y
                for i in J | {i - 1 for i in J}
            )
            a = defaultdict(F)
            a[frozenset()] = e
            for i in J:
                for k, v in raw(frozenset([i])).items():
                    a[k] -= v
            scale = (-y * y) ** (len(I) - len(J))
            for k, v in multiply(raw(J), a).items():
                out[k] += v * scale
            if len(J) == len(I) - 1:
                for k, v in raw(J).items():
                    out[k] -= v * y**3 * (4 - 5 * y)
        for D, v in lead(I).items():
            for i in D:
                out[D - {i}] += v * y * y
        return out

    W = defaultdict(F)
    for h in range(4):
        I = frozenset([0, h])
        for q, part in enumerate([lead(I), first(I)]):
            for A, v in part.items():
                if 1 <= len(A) <= 2:
                    W[q, 1, h, max(A) - min(A)] -= v
                elif q == 0 and len(A) == 3:
                    for T, w in lead(A).items():
                        if 1 <= len(T) <= 2:
                            W[1, 2, h, max(T) - min(T)] -= v * w
    L = {(q, l, k - 3): v for (q, l, h, k), v in W.items() if h == 3 and v}
    V = defaultdict(F, {k: v for k, v in W.items() if k[2] < 3})
    for (q, l, b), v in L.items():
        for h in (1, 2):
            if h + b:
                V[q, l, h, abs(h + b)] -= v * (1 if h + b > 0 else -1)
    V[0, 0, 0, 0] = -1
    V[1, 0, 0, 0] = 1
    return L, {k: v for k, v in V.items() if v}


def slope():
    y = F(3, 5)
    L, V = blocks(y)
    alpha = y * (1 - y)
    t = 1 / (4 * alpha**2)
    b = sum(v * t**l for (q, l, d), v in L.items() if q == 1)
    assert b == F(2, 5)
    # At the moving upper edge L has no variation to order one as a polynomial in H.
    for k in range(-2, 3):
        assert (
            sum(v * t**l * (1 if q else l * b) for (q, l, d), v in L.items() if d == k)
            == 0
        )
    A = [
        [[F(int(i == h and not j)) for h in range(3)] for i in range(3)]
        for j in range(2)
    ]
    for (q, l, h, k), v in V.items():
        for i in range(3):
            w = v * t**l * (4 * min(i, k) if k else int(i == 0))
            A[q][i][h] += w
            if not q:
                A[1][i][h] += w * l * b
    z = [F(0), F(0)]
    for perm in permutations(range(3)):
        u, v = (-1) ** sum(i > j for i, j in combinations(perm, 2)), 0
        for i, h in enumerate(perm):
            v = u * A[1][i][h] + v * A[0][i][h]
            u *= A[0][i][h]
        z[0] += u
        z[1] += v
    assert z[0] == 0
    dy = -F(3, 4) / (y * y * alpha)
    return b, A, z[1], -z[1] / dy


if __name__ == "__main__":
    b, A, u, v = slope()
    print("relative shift of the edge in t", b)
    for a in A:
        for row in a:
            print(*row)
    print("determinant derivative", u, "threshold slope", v)
    assert (u, v) == (F(-95, 27), F(-152, 375))
