"""Convert the highest area band into exact mixed loop coefficients."""

from fractions import Fraction as F
from math import comb
from functools import lru_cache
from rod_pressure import pressure
from polar_rebuild import need, compress, reconstruct


def in_band(a, b, j):
    return j >= 0 and a >= j + 2 and b >= j + 2 and (a - j - 2) * (b - j - 2) <= j + 2


@lru_cache(None)
def edge(n, l, a):
    ans = [0] * (2 * a + 1)
    for i in range(min(n - l, a) + 1):
        for t in range(min(a - i, 2 * l) + 1):
            k = a - i - t
            ans[t + 2 * k] += (
                (-1) ** (t + k)
                * comb(n - l, i)
                * comb(2 * l, t)
                * comb(n + l + k - 1, k)
            )
    return tuple((x, v) for x, v in enumerate(ans) if v)


def terms(a, b, j):
    if not in_band(a, b, j):
        raise ValueError("outside the high area band")
    N = a + b - j
    for l in range(2, b - j + 1):
        for m in range(2, a - j + 1):
            for n in range(l + m + j, min(l * m, N) + 1):
                h = pressure(l, m, l * m - n)
                t = 0
                for i, x in edge(n, l, a):
                    for k, y in edge(n, m, b):
                        s = N - n - i - k
                        if s >= 0:
                            t += (
                                x
                                * y
                                * (
                                    comb(s + 2 * j, 2 * j)
                                    + (comb(s - 1 + 2 * j, 2 * j) if s else 0)
                                )
                            )
                if t and h:
                    yield l, m, n, h, t


def coefficient(a, b, j):
    return sum((h * t for l, m, n, h, t in terms(a, b, j)), F(0))


def known(b, j):
    return sum(in_band(b + i, b, j) for i in range(need(b, j)))


def fill(data, n, p=65521):
    out = {}
    for b in range(2, n + 1):
        for j in range(b - 1):
            k = known(b, j)
            z = []
            for i in range(k):
                x = coefficient(b + i, b, j)
                z.append(x.numerator * pow(x.denominator, -1, p) % p)
            if k < need(b, j):
                tail = data[b, j]
                assert len(tail) == need(b, j) - k
                z.extend(tail)
            out[b, j] = z
    return out


def validate(report=False):
    import numpy as np
    from polar_second import read_polar
    from loop_core import read

    tab = read_polar()
    n = max(tab)
    reduced = {}
    ref = compress(tab, n)
    for (b, j), row in ref.items():
        k = known(b, j)
        if k < len(row):
            reduced[b, j] = row[k:]
    data = fill(reduced, n)
    assert data == ref
    result = reconstruct(data, n)
    for b in range(2, n + 1):
        assert np.array_equal(result[b], tab[b])
    exact = 0
    for b, (N, D) in read().items():
        H = {(i, j): x for i, j, x in N}
        for j in range(b - 1):
            c = []
            for a in range(17):
                c.append(
                    F(H.get((a, j), 0), b) - sum(x * y for x, y in zip(D[1:], c[::-1]))
                )
                if in_band(a, b, j):
                    assert c[-1] == coefficient(a, b, j), (a, b, j)
                    exact += 1
    if report:
        print("sixth-order inputs", list(terms(6, 6, 2)))
        print("sixth-order value", coefficient(6, 6, 2))
        print("exact comparisons", exact)
        for b in range(2, n + 1):
            total = sum(need(b, j) for j in range(b - 1))
            count = sum(known(b, j) for j in range(b - 1))
            print(b, total, count, total - count)
    return sum(map(len, reduced.values())), exact


if __name__ == "__main__":
    stats = validate(True)
    assert stats == (279, 174) and coefficient(6, 6, 2) == 47
    print("remaining data, exact tests", stats)
