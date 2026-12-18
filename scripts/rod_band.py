"""Explicit outer coefficients of the trivariate inverse series."""

from math import comb, prod
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache


def leading(a, b, d):
    """Coefficient from the nearest poles for a,b >= 2."""
    k = (a - 1) * (b - 1) - d
    if k < 0:
        return 0
    c = [1] + [0] * k
    for j in range(1, min(k, b) + 1):
        exponent = (d - b + 3 if j == b else 4) - int(j == 1)
        for _ in range(max(0, exponent)):
            for u in range(j, k + 1):
                c[u] += c[u - j]
        for _ in range(max(0, -exponent)):
            for u in range(k, j - 1, -1):
                c[u] -= c[u - j]
    return c[k]


def shapes(b, p):
    """Proper, nearly full intervals, represented by the two missing ends."""
    return [(i, k - i) for k in range(1, min(b, p + 2)) for i in range(k + 1)]


@lru_cache(None)
def correction(a, b, p):
    if not 0 <= p <= b - 3:
        raise ValueError("band")
    masks = shapes(b, p)
    # E[m,k] counts nested proper intervals. Each length with d missing
    # rows carries w^(d-1). There is one independent sequence on each side.
    E = [[0] * (p + 1) for _ in range(a + p + 1)]
    E[0][0] = 1
    state = {(i, j, i + j - 1): 1 for i, j in masks}
    for m in range(1, a + p + 1):
        nxt = defaultdict(int)
        for (i, j, k), count in state.items():
            E[m][k] += count
            for u, v in masks:
                h = k + u + v - 1
                if h <= p and u <= i and v <= j:
                    nxt[u, v, h] += count
        state = nxt

    def nested_pair(degree):
        return sum(
            E[i][k] * E[a + j - i][degree - j - k]
            for j in range(degree + 1)
            for i in range(a + j + 1)
            for k in range(degree - j + 1)
        )

    long = nested_pair(p) - nested_pair(p - 1)
    # A path of a proper columns with at least one occurrence at the top.
    # e counts horizontal starts. E_area-e is the total adjacent overlap.
    states = {(i, j, i + j - 1, b - i - j, i == 0): 1 for i, j in masks}
    for _ in range(1, a):
        nxt = defaultdict(int)
        for (i, j, k, e, hit), count in states.items():
            for u, v in masks:
                h = k + u + v - 1
                f = e + max(i - u, 0) + max(j - v, 0)
                if h <= p and f <= b:
                    nxt[u, v, h, f, hit or u == 0] += count
        states = nxt
    short = 0
    for (i, j, k, e, hit), count in states.items():
        if hit and (k == p or k == p - 1):
            area = a * (b - 1) - k
            short += (1 if k == p else -1) * count * comb(area - e + int(k == p), b - e)
    return short - long


def coefficient(a, b, d):
    """A whole band including a-1 through a+b-3 in the deficit."""
    if not a >= b:
        a, b = b, a
    if d < 0:
        return 0
    if b == 0:
        return int((a, d) in ((0, 0), (1, 0), (0, 1)))
    if b == 1:
        return int(d == 0)
    k = (a - 1) * (b - 1) - d
    if k < 0:
        return 0
    if k >= a + b - 2:
        raise ValueError("outside the certified band")
    return leading(a, b, d) + (correction(a, b, k - a) if k >= a else 0)


def closed(a, b, d):
    """Closed form, no interval enumeration."""
    if min(a, b) < 2 or d < 0:
        return coefficient(a, b, d)
    L = (a - 1) * (b - 1) - d
    if L < 0:
        return 0
    if L >= a + b - 2:
        raise ValueError("outside the certified band")
    # U_L is independent of a and b. Calculate it using integer partitions.
    c = [1] + [0] * L
    for j in range(1, L + 1):
        for _ in range(4 - int(j == 1)):
            for i in range(j, L + 1):
                c[i] += c[i - j]
    return leading(a, b, d) + leading(b, a, d) - c[-1]


def isotropic(n, d):
    """Return [v^d] B_n for each complete band."""
    m = n - d
    if n == 2 and d == 0:
        return 1
    if d < 0 or m < 2 or (m * m) // 4 - (n - 1) >= m - 2:
        raise ValueError("not a whole band")
    return sum(closed(a, m - a, d) for a in range(1, m))


def subleading(b, r):
    """Residue after multiplying F_b by 1-s*r^(b-1) at s=r^(1-b)."""
    w = 1 / Q(r)
    if b == 1:
        return Q(1)
    return (
        (1 - w)
        * w ** (b - 1)
        * (1 - w**b) ** (b - 2)
        / prod((1 - w**i) ** 4 for i in range(1, b))
    )


def nested_value(b, r):
    """Compute the same residue by summing nested subset chains at the pole."""
    r = Q(r)
    f = [Q(1)]
    for i in range(1, b + 1):
        p = f[-1] + sum(
            r ** (j - b) * f[j] * (f[i - j - 1] if j < i - 1 else 1)
            for j in range(1, i)
        )
        if i == b:
            return (r - 1) * p * p / (r - r ** (1 - b)) ** b
        f.append(p / (1 - r ** (i - b)))


if __name__ == "__main__":
    for b in range(1, 11):
        for r in [Q(2), Q(7, 5), Q(1, 3)]:
            assert nested_value(b, r) == subleading(b, r)
    for a, b in [(3, 3), (4, 4), (5, 4), (5, 5), (6, 4), (10, 8)]:
        print(a, b, [(i, correction(a, b, i)) for i in range(b - 2)])
