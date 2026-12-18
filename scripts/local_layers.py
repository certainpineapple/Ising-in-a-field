"""Pressure using the two first length coefficients of the projected determinant.
Each Markov column is computed in a local half-plane by pinning. It only
uses surplus orders <= N-3. No plane coefficients or large-cylinder inputs.
Reference algorithm for small N. Modular arithmetic, prime auxiliary period.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
from time import perf_counter

from corner_poles import reduce_fraction, evaluate
from box_strips import strip

P = 1000000007


def add(a, b, c=1):
    for m, v in b.items():
        a[m] = a.get(m, 0) + c * v
    return a


def product(a, b, L, p):
    z = defaultdict(int)
    for h, s in a.items():
        for j, t in b.items():
            m = h | j
            if m.bit_count() <= L:
                z[m] += s * t
    return {x: v % p for x, v in z.items() if v % p}


def local(I, n, y, k, L, p):
    """Coefficients of X^(-|I|) K m_I. If n=None, the line has no wrap,
    min(I)>=0 and bit h+k+1 represents x_h.
    """
    offset = k + 1 if n is None else 0

    def site(h):
        return h if n is None else h % n

    pin = {(1, i) for i in I}

    def adjacent(v):
        j, h = v
        yield j + 1, h
        yield j + 1, site(h - 1)
        if j > 1:
            yield j - 1, h
            yield j - 1, site(h + 1)

    sites = set(pin)
    for _ in range(k):
        sites = sites.union(*(set(adjacent(v)) for v in sites))

    # Every freely chosen vertex pays Y for each positive or absent parent.
    # For a vertex in the first row the two parents are Boolean variables.
    @lru_cache(None)
    def boundary(B):
        out = {0: 1}
        for h in B:
            for j in (h, site(h + 1)):
                out = product(out, {0: y, 1 << (j + offset): (1 - y) % p}, L, p)
        return out

    def part(d, fixed):
        s = defaultdict(int)
        for A in combinations(sites - fixed, d):
            first = tuple(sorted(h for j, h in A if j == 1))
            m = sum(
                int((j - 1, h) not in A and (j - 1, h) not in fixed)
                + int(
                    (j - 1, site(h + 1)) not in A and (j - 1, site(h + 1)) not in fixed
                )
                for j, h in A
                if j > 1
            )
            add(s, boundary(first), pow(y, m, p))
        return {a: b % p for a, b in s.items() if b % p}

    den = [{0: 1}]
    cond = [boundary(tuple(I))]
    for j in range(1, k + 1):
        den.append(part(j, set()))
        num = product(cond[0], part(j, pin), L, p)
        for h in range(1, j + 1):
            add(num, product(cond[j - h], den[h], L, p), -1)
        cond.append({a: b % p for a, b in num.items() if b % p})
    return cond


def canonical(A, n):
    return min((tuple(sorted((h - c) % n for h in A)), c) for c in A)


def kernel(N, n, y, p):
    """Rows in an orbit basis, with the shift kept as a cyclic exponent."""
    labels = []
    for i in range(1, N):
        for rest in combinations(range(1, n), i - 1):
            v = (0,) + rest
            if canonical(v, n)[0] == v:
                labels.append(v)
    number = {v: i for i, v in enumerate(labels)}

    @lru_cache(None)
    def pos(m):
        v, h = canonical([i for i in range(n) if m >> i & 1], n)
        return number[v], h

    K = [defaultdict(dict) for _ in labels]
    for i, v in enumerate(labels):
        k = min(N - 3, N - 1 - len(v))
        M = max(len(v), N - len(v))
        for j, b in enumerate(local(v, n, y, k, M, p)):
            cost = len(v) + j
            for m, coeff in b.items():
                if not m:
                    continue
                if m.bit_count() + cost > N and m.bit_count() != len(v):
                    continue
                f, h = pos(m)
                if f != i and m.bit_count() + cost > N:
                    continue
                key = (cost, h)
                u = K[i][f]
                u[key] = (u.get(key, 0) + coeff) % p
    return labels, K


def cyc_product(x, y, n, N, p):
    z = defaultdict(int)
    for (i, h), b in x.items():
        for (j, g), a in y.items():
            if i + j <= N:
                z[i + j, (h + g) % n] += a * b
    return {k: v % p for k, v in z.items() if v % p}


def traces(labels, K, N, n, p):
    """Traces and the exterior square. No product of a singleton with itself."""
    S = [{} for _ in range(N + 1)]
    det = {}
    pref = {}
    for i, edges in enumerate(K):
        loop = edges.get(i, {})
        if loop:
            add(det, cyc_product(pref, loop, n, N, p))
            add(pref, loop)
        for j, a in edges.items():
            if j < i and i in K[j]:
                add(det, cyc_product(a, K[j][i], n, N, p), -1)
    S[1] = pref
    for start, v in enumerate(labels):
        if len(v) > N - 2:
            break

        def walk(i, steps, degree, h, w):
            if i == start and steps >= 2:
                key = (degree, h % n)
                S[steps][key] = S[steps].get(key, 0) + w
            if degree + len(labels[i]) > N:
                return
            for f, edge in K[i].items():
                if f != start and degree + len(labels[i]) + len(labels[f]) > N:
                    continue
                for (c, r), x in edge.items():
                    if degree + c <= N:
                        walk(f, steps + 1, degree + c, h + r, w * x % p)

        walk(start, 0, 0, 0, 1)
    return S, det


def convolution(x, y, N, p):
    return [sum(x[i] * y[j - i] for i in range(j + 1)) % p for j in range(N + 1)]


def local_pressure(N, Y, n, p=P):
    if (
        N < 3
        or n <= max((N - 1) ** 2, N * N // 2, 2 * N)
        or any(n % j == 0 for j in range(2, isqrt(n) + 1))
    ):
        raise ValueError("use prime n above all period thresholds and N>=3")
    if p <= n or not 0 < Y < 1:
        raise ValueError("invalid parameters")
    y = reduce_fraction(Y, p)
    labels, K = kernel(N, n, y, p)
    S, det = traces(labels, K, N, n, p)

    @lru_cache(None)
    def logterm(l, h):
        # (n*l)^(-1) log(1+n S_l(h)), only the higher powers are used at l=1,2.
        v = [S[l].get((d, h), 0) % p for d in range(N + 1)]
        q = [0]
        for d in range(1, N + 1):
            q.append(
                (
                    v[d] * pow(l, -1, p)
                    - n * sum(b * q[b] * v[d - b] for b in range(1, d)) * pow(d, -1, p)
                )
                % p
            )
        return q

    H = [{}, {}, {}]
    for l, cap in ((1, N - 1), (2, N)):
        for h in range(n):
            alias = None
            for q in range(1, cap // l + 1):
                b = (q * h + n // 2) % n - n // 2
                if abs(q * l - b) + abs(b) <= cap:
                    if q > 1:
                        alias = logterm(q * l, b % n)
                    break
            g = logterm(l, h)
            for d in range(2 * l, cap + 1):
                v = (
                    S[l].get((d, h), 0) * pow(l, -1, p)
                    - g[d]
                    + (alias[d] if alias else 0)
                ) % p
                if v:
                    H[l][d, h] = v
    # D2 = wedge^2 K - S1*H1 + H2 + H1^2/2.
    add(det, cyc_product(S[1], H[1], n, N, p), -1)
    add(det, H[2])
    add(det, cyc_product(H[1], H[1], n, N, p), pow(2, -1, p))
    U = [
        (det.get((d, 1), 0) - det.get((d, 0), 0) - det.get((d, 2), 0)) % p
        for d in range(N + 1)
    ]
    assert all((det.get((d, 0), 0) - det.get((d, 2), 0)) % p == 0 for d in range(N + 1))
    c = {h: logterm(2 * h + 1, h) for h in range(1, (N - 1) // 2 + 1)}
    c[max(c) + 1] = [0] * (N + 1)
    tail = [0] * (N + 1)
    for h in range(1, (N - 1) // 2 + 1):
        addend = convolution(c[h], [x - 2 * y for x, y in zip(c[h], c[h + 1])], N, p)
        tail = [(x + y) % p for x, y in zip(tail, addend)]

    def short(i, j):
        return [reduce_fraction(t, p) for t in strip(i, j, Y, N)]

    b, e, f = short(1, 0), short(1, 1), short(2, 0)
    x = [0]
    for d in range(1, N + 1):
        x.append(
            (
                U[d]
                - tail[d]
                + b[d]
                + e[d]
                - 2 * f[d]
                + 2 * sum(c[1][k] * x[d - k] for k in range(1, d))
            )
            % p
        )
    return [i * (b[i] - x[i]) % p for i in range(N + 1)], dict(
        labels=len(labels), max_surplus=N - 3, U=U
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("N", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("--y", type=F, default=F(1, 4))
    ap.add_argument("--check")
    args = ap.parse_args()
    t = perf_counter()
    a, stats = local_pressure(args.N, args.y, args.n)
    print(a, stats, "elapsed", round(perf_counter() - t, 3))
    if args.check:
        import json
        from pathlib import Path

        rows = json.loads(Path(args.check).read_text("utf8"))["rows"]
        y = reduce_fraction(args.y, P)
        diff = [i for i, v in enumerate(a) if v != evaluate(rows[i], y, P)]
        print("differences", diff)
        if diff:
            raise ArithmeticError("coefficients disagree")
