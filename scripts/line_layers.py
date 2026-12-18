"""Connected traces on the infinite integer line. No auxiliary circumference.
Uses local half-plane conditional coefficients to surplus N-3, and two short
cylinders with period (2,0) and (1,1). Reference implementation, small N.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from time import perf_counter

from local_layers import local, convolution, P
from box_strips import strip
from corner_poles import reduce_fraction, evaluate


def shift(I, d):
    return tuple(i + d for i in I)


def logarithm(a, p):
    if a[0] != 1:
        raise ValueError("constant must be one")
    b = [0]
    for i in range(1, len(a)):
        b.append(
            (a[i] - pow(i, -1, p) * sum(j * b[j] * a[i - j] for j in range(1, i))) % p
        )
    return b


def line_pressure(N, Y, p=P, slack=0, check=False, tight=False):
    if not (N >= 3 and p > N and 0 < Y < 1 and slack >= 0):
        raise ValueError("bad order, modulus, temperature or slack")
    y = reduce_fraction(Y, p)

    @lru_cache(None)
    def edges(I):
        assert I[0] == 0 and 1 <= len(I) < N
        k = min(N - 3, N - 1 - len(I))
        M = max(len(I), N - len(I))
        out = []
        for r, a in enumerate(local(I, None, y, k, M, p)):
            d = len(I) + r
            for mask, v in a.items():
                if not mask:
                    continue
                s = mask.bit_count()
                if d + s > N and s != len(I):
                    continue
                J = tuple(i - k - 1 for i in range(mask.bit_length()) if mask >> i & 1)
                out.append((J, d, v))
        return out

    def weight(I, l, h, cap):
        dest = shift(I, h)
        ans = [0] * (cap + 1)
        single = [0] * (cap + 1)

        def walk(A, b, used, v, small):
            a = A[0]
            if used + len(A) + b - 1 > cap:
                return
            for J, c, t in edges(shift(A, -a)):
                if used + c + b - 1 > cap:
                    continue
                if b == 1:
                    if len(J) != len(dest) or shift(J, a) != dest:
                        continue
                    ans[used + c] += v * t
                    if small:
                        single[used + c] += v * t
                elif used + c + len(J) + b - 2 <= cap:
                    walk(shift(J, a), b - 1, used + c, v * t % p, small and len(J) == 1)

        walk(I, l, 0, 1, len(I) == 1)
        return ans, single

    stats = {}

    def connected(l, h, cap, remove):
        # width bound from the displacement of an active edge in the sheared coordinate
        L = 1 + (cap - 1) * max(abs(h), abs(l - h)) // l + slack
        if not tight:
            L = max(L, cap + slack)
        if cap < l:
            return [0] * (N + 1)
        by_span = [[0] * (cap + 1) for _ in range(L + 1)]
        omitted = None
        for m in range(1, cap - l + 2):
            for tail in combinations(range(1, L), m - 1):
                I = (0,) + tail
                a, b = weight(I, l, h, cap)
                dest = by_span[I[-1] + 1]
                for d, w in enumerate(a):
                    dest[d] = (dest[d] + w) % p
                if m == 1:
                    omitted = b

        def inc(L):
            return logarithm(
                [1]
                + [
                    sum((L - j + 1) * by_span[j][d] for j in range(1, L + 1)) % p
                    for d in range(1, cap + 1)
                ],
                p,
            )

        high = inc(L)
        low = inc(L - 1)
        if check and slack:
            prev = inc(L - 2)
            assert all((a - 2 * b + c) % p == 0 for a, b, c in zip(high, low, prev))
        a = [(x - z - (int(remove) * t)) % p for x, z, t in zip(high, low, omitted)]
        stats[l, h] = a
        return a + [0] * (N - cap)

    T0 = connected(2, 0, N, True)
    T1 = connected(2, 1, N, True)
    R = connected(1, -1, N - 1, True)
    C = connected(3, 1, N - 1, False)
    s = {0: [0] * (N + 1)}
    for J, d, v in edges((0,)):
        if len(J) == 1 and J[0] <= 0:
            j = -J[0]
            s.setdefault(j, [0] * (N + 1))[d] = v
    s1 = [(x * pow(3, -1, p) - z) % p for x, z in zip(C, R)]
    if check:
        assert s.get(1, [0] * (N + 1))[: N - 1] == s1[: N - 1]
    s[1] = s1
    W = [0] * (N + 1)
    for j, v in s.items():
        if not j:
            continue
        prev = s.get(j - 1, [0] * (N + 1))
        add = convolution(v, [a - 2 * b for a, b in zip(v, prev)], N, p)
        W = [(x + y) % p for x, y in zip(W, add)]
    u = strip(2, 0, Y, N)
    v = strip(1, 1, Y, N)
    ans = [
        j
        * (reduce_fraction(2 * u[j] - v[j], p) + T1[j] * pow(2, -1, p) - T0[j] + W[j])
        % p
        for j in range(N + 1)
    ]
    return ans, dict(
        traces=stats, s=s, columns=edges.cache_info().currsize, max_surplus=N - 3
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("N", type=int)
    ap.add_argument("--y", type=F, default=F(1, 4))
    ap.add_argument("--slack", type=int, default=0)
    ap.add_argument("--check")
    a = ap.parse_args()
    t = perf_counter()
    v, stats = line_pressure(a.N, a.y, slack=a.slack, check=True)
    print(v, "columns", stats["columns"], "elapsed", round(perf_counter() - t, 3))
    if a.check:
        from pathlib import Path
        import json

        ref = json.loads(Path(a.check).read_text("utf8"))["rows"]
        diff = [
            i
            for i, x in enumerate(v)
            if x != evaluate(ref[i], reduce_fraction(a.y, P), P)
        ]
        print("differences", diff)
        if diff:
            raise ArithmeticError("pressure mismatch")
