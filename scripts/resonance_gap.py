"""Next pole at odd surplus b-n, for ordinary H and j<=q-2."""

from functools import lru_cache
from collections import defaultdict
from math import factorial, gcd
from resonance_chain import primitive, arrangements, segment, pairs
from spin_cost import frequency
from axis_recurrence import cyclo
from axis_poles import value
from spin_refine import quotient
from spin_physical import read
from resonance_response import TABLE


@lru_cache(None)
def ways(q, n):
    initial = tuple(range(q))
    f = {initial: 1}
    for _ in range(n):
        g = defaultdict(int)
        for A, w in f.items():
            for k, a in enumerate(A):
                for b in (a - 1, a + 1):
                    if b in A:
                        continue
                    B = A[:k] + (b,) + A[k + 1 :]
                    g[tuple(x - B[0] for x in B)] += w
        f = g
    return tuple(
        f.get(tuple(k for k in range(q + 1) if k != a), 0) if 1 <= a <= q - 1 else 0
        for a in range(q + 1)
    )


def marked(q, l, r, p, coeff):
    h, z = arrangements(q, l)

    @lru_cache(None)
    def rec(m, k):
        if m == 0:
            return 1, 0
        a = 1 + (l - m) * (2 * h - 1) + 2 * (z - k)
        factor = 0
        if a > 1:
            u = pow(r, a, p)
            factor = (
                (1 - r * r)
                * pow((1 - u * r) * (1 - r * pow(u, -1, p)), -1, p)
                * coeff[a]
                % p
            )
        total = mark = 0
        for x in (0, 1):
            if 0 <= k - x < m:
                b = q - a - (2 * (h + x) - 1)
                w = segment(h + x, pow(r, a, p), pow(r, b, p), r, p)
                s, t = rec(m - 1, k - x)
                total += w * s
                mark += w * (t + factor * s)
        return total % p, mark % p

    return rec(l, z)


def gap_weight(q, j, d, r, p):
    assert 1 <= j <= q - 2 and d % 2 and (q % 2 == 0 or d < q)
    coeff = ways(q, d - 1)
    S = {}
    ans = 0
    for l, t in pairs(q, j):
        for i in (l, t):
            if i not in S:
                S[i] = marked(q, i, r, p, coeff)
        ans += 2 * S[l][1] * S[t][0]
    return ans % p


def gap_threshold(q, j):
    return min(
        (1 + 2 * arrangements(q, l)[0] for l, t in pairs(q, j) if l >= 2),
        default=float("inf"),
    )


def residue(row, q, e, r, p):
    N, D = row
    C = cyclo(q)
    R = quotient([1] + [0] * (q - 1) + [-1], C)
    for _ in range(e):
        D = quotient(D, C)
        if D is None:
            return 0
    while True:
        V = quotient(D, C)
        if V is None:
            break
        D, N = V, quotient(N, C)
        assert N is not None
    return value(N, r, p) * pow(value(R, r, p), e, p) * pow(value(D, r, p), -1, p) % p


def verify(tables, p=65521, g=17, report=False):
    cases = nonzero = checks = 0
    for (j, b), row in tables.items():
        for q in range(j + 2, b // 2 + 2):
            n = frequency(q, j)
            if n is None or b <= n:
                continue
            d = b - n
            if d % 2 == 0 or (q % 2 and d >= q):
                continue
            cases += 1
            nonzero += int(d >= gap_threshold(q, j))
            for k in range(1, q // 2 + 1):
                if gcd(q, k) != 1:
                    continue
                r = primitive(q, p, g, k)
                actual = residue(row, q, d, r, p)
                expected = factorial(2 * j) * gap_weight(q, j, d, r, p) % p
                if report:
                    print(
                        "q,j,b,d,k", q, j, b, d, k, "expected", expected, "got", actual
                    )
                assert expected == actual, (q, j, b, d, k, expected, actual)
                checks += 1
    return cases, nonzero, checks


if __name__ == "__main__":
    counts = verify({**read(), **read(TABLE)}, report=True)
    assert counts == (6, 2, 8)
    print(counts)
