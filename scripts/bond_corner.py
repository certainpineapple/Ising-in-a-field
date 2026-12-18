"""Independent rational counts and exact modular pivot tests for the high-T corner."""

from collections import Counter
from fractions import Fraction as F
from corner_exterior import edge, grade
from wall_corner import scan


def loads(n, ports):
    edges = Counter()
    sites = Counter()
    crosses = Counter()
    # Reflection gives the other half. Positions x below are ordinary y coordinates.
    for i in range(1, n + 1):
        a = 2 * i - 1
        points = {F(0), F(1, 2)}
        for j in (i, i + 1):
            points.update(F(x, 2 * j - 1) for x in range(j))
            den = 2 * j - 2 + ports
            if den:
                points.update(F(2 * x - ports, 2 * den) for x in range(1, j))
        points = sorted(points)
        for low, high in zip(points, points[1:]):
            U = (low + high) / 2
            wt = high - low

            def cut(i):
                return int((2 * i - 2 + ports) * U + F(ports, 2)) + 1 - ports

            def pivot(i):
                return int((2 * i - 1) * U) + 1

            first, last = cut(i), cut(i + 1)
            s, w = pivot(i), pivot(i + 1)
            assert s in (first, first + 1)
            sites[i, s] += a * wt
            edges[i, first] += (a - 1 + ports) * wt
            if first < last and i < n:
                assert last - first == 1
                if s == last:
                    price = a - 1 + ports
                else:
                    assert w == last
                    price = a + 1 + ports
                crosses[i, last] += price * wt
    for i in range(1, n + 1):
        for y in range(1, i + 1):
            assert sites[i, y] == F(1 if i == y else 2, 2)
            if i < n:
                assert crosses[i, y] < 1
        for x in range(1, i):
            assert edges[i, x] == 1
        if ports:
            assert edges[i, 0] == F(1, 2)
    return max(crosses.values(), default=0)


def check(n, a, v, p=101, F0=3):
    # q=(1-z^2)/(1+z^2) with z=p**a, so q^(-2)-1 is 4*p**(2a) to first order.
    N = 1 << n
    mod = p ** ((2 * a + v) * n * n + 1)
    z = p**a
    q = (1 - z * z) * pow(1 + z * z, -1, mod) % mod
    r = 2 * z * pow(1 + z * z, -1, mod) % mod
    X = F0 * p**v
    C = scan(n, q, X, mod)
    A = edge(C, q, r, mod)
    Z = 1 + F0 if not v else 1
    for _ in range(2):
        for row in C:
            for j in range(1, n):
                bit = 1 << j
                for i in range(N):
                    if i & bit:
                        row[i] = (row[i] - X * row[i - bit]) % mod
        C = list(map(list, zip(*C)))
    for ports, matrix in enumerate((C, A)):
        costs = [
            (2 * a + v) * grade(i) - (1 - ports) * 2 * a * i.bit_count()
            for i in range(N)
        ]
        order = sorted(range(N), key=lambda x: (costs[x], x))
        for j, i in enumerate(order):
            # The raw centre already has equal spins. Shear the other end sites.
            g = grade(i)
            nlinks = g - (1 - ports) * i.bit_count()
            unit = (
                4**nlinks
                * F0**g
                * pow(
                    Z,
                    n * n - 2 * g
                    if ports
                    else (n - 1) ** 2 - 2 * (g - (i & 1) - 2 * (i >> 1).bit_count()),
                    p,
                )
            ) % p
            scale = p ** costs[i]
            x = matrix[i][i]
            assert x % scale == 0 and x // scale % p == unit, (
                n,
                i,
                a,
                v,
                ports,
                x // scale % p,
                unit,
            )
            inv = pow(x // scale, -1, mod // scale)
            tail = order[j + 1 :]
            assert all(
                matrix[l][i] == matrix[i][l] and matrix[l][i] % (scale * p) == 0
                for l in tail
            )
            for l in tail:
                factor = matrix[l][i] // scale * inv % (mod // scale)
                if factor:
                    for h in tail:
                        matrix[l][h] = (matrix[l][h] - factor * matrix[i][h]) % mod
    return N


def validate(n=6):
    print("crossing maxima", loads(15, 0), loads(15, 1), flush=True)
    return [
        sum(check(i, a, v) for i in range(1, n + 1))
        for a, v in ((1, 0), (1, 1), (1, 2), (2, 1))
    ]


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=7)
    n = p.parse_args().n
    results = validate(n)
    assert results == [(1 << (n + 1)) - 2] * 4
    print("pivot counts in each of two bases", results)
