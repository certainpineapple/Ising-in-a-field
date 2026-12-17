"""Area-resolved cyclically non-backtracking walks. Only exact integers.
For each n and a, count walks based at the origin with signed area a.
Use magnetic adjacency traces and Kronecker substitution.
"""

from functools import lru_cache
from math import comb


def lattice_counts(n):
    a, b = [2], [0, 1]
    for j in range(2, n + 1):
        z = [0] + b
        for i, c in enumerate(a):
            z[i] -= 3 * c
        a, b = b, z
        if j % 2 == 0:
            yield (j, 2 + sum(z[i] * comb(i, i // 2) ** 2 for i in range(0, j + 1, 2)))


def quarter(i, j):
    if i == j == 0:
        return (0, 0)
    while not (i > 0 and j >= 0):
        i, j = -j, i
    return i, j


@lru_cache(None)
def area_counts(n=80):
    # Adjacent step shifts the doubled signed area by det(old position,step).
    # Bias the n-th step by n-1 so that no negative shifts occur.
    if n < 4 or n % 2:
        raise ValueError("even cutoff >= 4")
    bits = 2 * n + 3
    mask = (1 << bits) - 1
    old = {(0, 0): 2}
    now = {(1, 0): 1}
    raw = dict(lattice_counts(n))
    out = {}
    for l in range(2, n + 1):
        nxt = {}
        w = min(l, n - l)
        for x in range(w + 1):
            for y in range((l - x) % 2, w + 1 - x, 2):
                if x == 0 and y != 0:
                    continue
                r = -(3 * old.get((x, y), 0) << ((2 * l - 3) * bits))
                for dx, dy in [(1, 0), (0, 1), (-1, 0), (0, -1)]:
                    a = now.get(quarter(x - dx, y - dy), 0)
                    if a:
                        r += a << ((l - 1 + x * dy - y * dx) * bits)
                nxt[x, y] = r
        old, now = now, nxt
        if l % 2 == 0:
            z = now[0, 0] + (2 << (l * (l - 1) // 2 * bits))
            offset = l * (l - 1) // 2
            top = l * l // 16
            row = tuple((z >> ((offset + 2 * a) * bits)) & mask for a in range(top + 1))
            s = row[0] << (offset * bits)
            for a, v in enumerate(row[1:], 1):
                s += v << ((offset - 2 * a) * bits)
                s += v << ((offset + 2 * a) * bits)
            if s != z or 2 * sum(row) - row[0] != raw[l]:
                raise ArithmeticError("encoding")
            out[l] = row
    return out


if __name__ == "__main__":
    for l, row in area_counts().items():
        print(l, sum(row), row[-1], row[:6] if l < 16 else "")
