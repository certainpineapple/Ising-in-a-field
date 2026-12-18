"""Wall and site grades of square Ising corners. Exact integer and rational checks."""

from fractions import Fraction as F
from collections import Counter
from math import lcm
from corner_exterior import grade, raw


def wall(s):
    d = s ^ (s >> 1)
    return sum(2 * (i + 1) for i in range(d.bit_length()) if d >> i & 1)


def point(i, j):
    return (i, j + 1) if j < i else (2 * i - 1 - j, i)


def edge(x, y):
    return tuple(sorted([x, y]))


def congestion(n):
    mass = Counter()
    sites = Counter()
    for i in range(1, n + 1):
        den = lcm(2 * i - 1, 2 * i, 2 * i + 1)
        for m in range(den):
            left = (2 * i - 1) * m // den
            middle = 2 * i * m // den
            right = (2 * i + 1) * m // den
            sites[point(i, left)] += F(2 * i - 1, den)
            inward = middle - int(middle >= i)
            outward = middle + int(middle >= i)
            assert 0 <= right - left <= 2
            segment = [point(i, left), point(i, inward), point(i + 1, outward)]
            if i < n:
                segment.append(point(i + 1, right))
            for u, v in zip(segment, segment[1:]):
                if u == v:
                    continue
                assert abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1
                mass[edge(u, v)] += F(2 * i, den)
    for x in range(1, n + 1):
        for y in range(1, n + 1):
            assert sites[x, y] == 1
            for u, v in ((x + 1, y), (x, y + 1)):
                weight = mass[edge((x, y), (u, v))]
                if max(u, v) > max(x, y):
                    expected = 1
                else:
                    expected = F(2 * min(x, y), 2 * max(x, y) - 1)
                assert weight == expected, (x, y, u, v, weight, expected)
    assert len(mass) == 2 * n * n
    return len(mass)


def scan(n, q, X, mod=None):
    """Move one position at a time. Never divide by q."""
    seen = {(x, 1) for x in range(1, n + 1)}
    cut = sorted(seen)
    size = 1 << n

    def reduce(v):
        return v % mod if mod else v

    matrix = []
    for s in range(size):
        a = [0] * size
        a[s] = reduce(
            X ** s.bit_count()
            * q ** ((s ^ (s >> 1)).bit_count() + int(n == 1) * (s & 1))
        )
        matrix.append(a)
    moves = [((i, j), (i, j + 1), i - 1) for j in range(1, n) for i in range(n, j, -1)]
    moves = moves + [(b[::-1], a[::-1], i) for a, b, i in reversed(moves)]
    for old, v, i in moves:
        x, y = v
        assert cut[i] == old and v not in seen
        prev = [
            (a, b)
            for a, b in ((x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1))
            if (a, b) in seen and (a, b) != old
        ]
        inds = [cut.index(p) for p in prev]
        mask = 1 << i
        for j in range(size):
            if j & mask:
                continue
            r = sum((j >> k) & 1 for k in inds)
            c = q**r
            d = X * q ** (len(inds) - r + int(x == n) + int(y == n))
            a, b = matrix[j], matrix[j + mask]
            matrix[j] = [reduce(c * (u + q * w)) for u, w in zip(a, b)]
            matrix[j + mask] = [reduce(d * (q * u + w)) for u, w in zip(a, b)]
        seen.add(v)
        cut[i] = v
    assert len(seen) == n * n and cut == [(1, y) for y in range(1, n + 1)]
    return matrix


def grades(n, u, v):
    return [u * wall(s) + v * grade(s) for s in range(1 << n)]


def pivots(n, u, v, p=101, q0=2, x0=3):
    costs = grades(n, u, v)
    mod = p ** (max(costs) + 1)
    A = scan(n, q0 * p**u, x0 * p**v, mod)
    order = sorted(range(1 << n), key=lambda s: (costs[s], s))
    for k, i in enumerate(order):
        scale = p ** costs[i]
        lead = q0 ** wall(i) * x0 ** grade(i)
        pivot = A[i][i]
        assert pivot % scale == 0 and (pivot // scale - lead) % p == 0, (
            n,
            i,
            costs[i],
            pivot,
        )
        inv = pow(pivot // scale, -1, mod // scale)
        tail = order[k + 1 :]
        assert all(A[i][j] == A[j][i] and A[i][j] % (p * scale) == 0 for j in tail)
        for j in tail:
            mult = A[j][i] // scale * inv % (mod // scale)
            if mult:
                for l in tail:
                    A[j][l] = (A[j][l] - mult * A[i][l]) % mod
    return len(order)


def spectrum_counts(T, u=1, v=0):
    """Count grades < T. Spin variables outside a finite interval are zero."""
    if not (u > 0 and v >= 0 and T >= 1):
        raise ValueError
    # positions 1,...,floor((T-1)/(2u)); any higher last negative costs >=T
    f = [[1] + [0] * (T - 1), [0] * T]
    for i in range((T - 1) // (2 * u), 0, -1):
        g = [[0] * T for _ in range(2)]
        for s in range(2):
            for r in range(2):
                shift = u * (2 * i) * (s ^ r) + v * (2 * i - 1) * s
                for d in range(T - shift):
                    g[s][shift + d] += f[r][d]
        f = g
    return [x + y for x, y in zip(*f)]


def verify(n=6):
    for j in range(1, 5):
        assert scan(j, 2, 3) == raw(j, 2, 3)
    assert congestion(15) == 450
    totals = []
    for u, v in ((1, 0), (1, 1), (1, 2), (2, 1)):
        total = sum(pivots(j, u, v) for j in range(1, n + 1))
        for j in range(1, 10):
            T = 2 * u * (j + 1)
            counts = Counter(grades(j, u, v))
            assert spectrum_counts(T, u, v) == [counts[k] for k in range(T)]
        totals.append(total)
    return totals


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=7)
    opts = p.parse_args()
    results = verify(opts.n)
    assert results == [(1 << (opts.n + 1)) - 2] * 4
    print("pivot comparisons", results)
    for u, v in ((1, 0), (1, 1), (1, 2), (2, 1)):
        print("q,X", u, v, "grade<100", sum(spectrum_counts(100, u, v)))
