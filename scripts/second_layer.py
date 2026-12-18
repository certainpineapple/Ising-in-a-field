"""Finite cyclic projection of the first two layers.
Integer Y samples, exact modular arithmetic. The core routine uses no
cylinder data, tabulated planar coefficients or known leading-layer formula.
"""

from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from math import gcd, comb
from time import perf_counter

P = 2**521 - 1


@lru_cache(None)
def powers(n, p):
    if (p - 1) % n:
        raise ValueError("field does not contain the cyclic group")
    for a in range(2, 100):
        b = pow(a, (p - 1) // n, p)
        vals = [pow(b, j, p) for j in range(n)]
        if len(set(vals)) == n and pow(b, n, p) == 1:
            return vals
    raise ArithmeticError("primitive root not found")


def labels(n):
    if n < 7 or gcd(n, 6) != 1:
        raise ValueError("use n coprime to six")
    rows = [(0,)] + [(0, i) for i in range(1, n // 2 + 1)]
    for i in range(1, n):
        for j in range(1, n - i):
            k = n - i - j
            if (i, j, k) < min((j, k, i), (k, i, j)):
                rows.append((0, i, i + j))
    assert len(rows) == sum(comb(n, i) for i in (1, 2, 3)) // n
    return rows


def columns(n, Y):
    """Build the leading Markov columns and one correction by Boolean products.
    A on singleton/pairs. A1 its derivative. A2 via a single visit to a triple.
    Return cyclic arrays using a sparse integer polynomial for each matrix entry.
    """
    rows = labels(n)
    N = n // 2 + 1
    orbits = {
        tuple(sorted((h + j) % n for j in y)): (i, h)
        for i, y in enumerate(rows)
        for h in range(n)
    }

    @lru_cache(None)
    def site(j):
        return {
            (0, 0): Y * Y,
            (1, 0): Y * (1 - Y),
            (0, 1): Y * (1 - Y),
            (1, 1): (1 - Y) ** 2,
        }

    def times(F, j):
        nxt = defaultdict(int)
        for (b, c), x in site(j).items():
            hi = (1 << j if b else 0) | (1 << ((j + 1) % n) if c else 0)
            for t, a in F.items():
                nxt[t | hi] += a * x
        return nxt

    @lru_cache(None)
    def lookup(bits):
        return orbits[tuple(j for j in range(n) if bits >> j & 1)]

    def blank():
        return defaultdict(int)

    A = defaultdict(blank)
    A1 = defaultdict(blank)
    A2 = defaultdict(blank)
    tr3 = blank()
    via = defaultdict(list)
    for col, y in enumerate(rows):
        f = {0: 1}
        for j in y:
            f = times(f, j)
        for bits, c in f.items():
            if not bits or bits.bit_count() > 3 or not c:
                continue
            i, h = lookup(bits)
            if col < N:
                if i < N:
                    A[i, col][h] += c
                else:
                    via[i].append((col, h, c))
            else:
                if i == col:
                    tr3[h] += c
                if i < N:
                    for col0, h0, b in via.get(col, ()):
                        A2[i, col0][(h + h0) % n] += b * c
        if col >= N:
            continue
        ap = sum(
            Y ** (int(j not in y) + int((j + 1) % n not in y)) - Y * Y for j in range(n)
        )
        df = defaultdict(int, {k: c * ap for k, c in f.items()})
        for j in y:
            for k, c in times(f, j).items():
                df[k] -= c
        for bits, c in df.items():
            if not bits or bits.bit_count() > 2 or not c:
                continue
            i, h = lookup(bits)
            A1[i, col][h] += c
    return A, A1, A2, tr3


def scalar_terms(n, D, Y, A, A1, p):
    """Logarithm correction from two and three copies and the extra windings."""
    N = n // 2 + 1

    def prod(x, y):
        z = defaultdict(int)
        for i, a in x.items():
            for j, b in y.items():
                z[(i + j) % n] += a * b
        return z

    g0 = [{0: 1}]
    for _ in range(2 * D + 1):
        g0.append(prod(g0[-1], A[0, 0]))
    g1 = [{}, defaultdict(int, A1[0, 0])]
    for i in range(1, N):
        for j, c in A[i, i].items():
            g1[1][j] += c
    bc = prod(A[0, 1], A[1, 0])
    for l in range(2, 2 * D + 1):
        z = prod(g0[l - 1], A1[0, 0])
        for j, c in prod(g0[l - 2], bc).items():
            z[j] += c
        g1.append({j: l * c for j, c in z.items() if c})
    H = [{}]
    H1 = [{}]
    for l in range(1, D + 1):
        a = defaultdict(int)
        b = defaultdict(int)
        for h, v in g0[l].items():
            a[h] += n * v * v * pow(2 * l, -1, p)
            b[h] += n * v * g1[l].get(h, 0) * pow(l, -1, p)
            if l == 1:
                b[h] -= n * n * v**3 * pow(3, -1, p)
        for j in range(1, 2 * l + 1, 2):
            h = (j * pow(2, -1, n)) % n
            a[h] += g0[2 * l].get(j, 0) * pow(2 * l, -1, p)
            b[h] += g1[2 * l].get(j, 0) * pow(2 * l, -1, p)
        if l == 1:
            for j in (1, 2):
                b[j * pow(3, -1, n) % n] += g0[3].get(j, 0) * pow(3, -1, p)
        H.append({j: c % p for j, c in a.items()})
        H1.append({j: c % p for j, c in b.items()})
    return H, H1


def mode(D, n, p, W, A, A1, A2, tr3, H, H1):
    """One scalar frequency. Uses Schur elimination of triples, then the singleton."""

    def at(v):
        return sum(W[j] * c for j, c in v.items()) % p

    N = n // 2

    def evalmat(R):
        return {ij: at(v) for ij, v in R.items()}

    F = evalmat(A)
    a = F[0, 0]
    inv = pow(a, -1, p)
    b = [F.get((0, j), 0) for j in range(1, N + 1)]
    c = F[1, 0]
    if any(F.get((j, 0), 0) for j in range(2, N + 1)):
        raise ArithmeticError("singleton spread")

    def eliminate(R):
        S = {(j - 1, i - 1): t for (i, j), t in R.items() if min(i, j) > 0}
        # Entries stored transposed so that we take tr(G S) by a dot product.
        for j in range(1, N + 1):
            S[j - 1, 0] = S.get((j - 1, 0), 0) - c * inv * R.get((0, j), 0)
        for i in range(1, N + 1):
            w = (R.get((i, 0), 0) - (i == 1) * c * inv * R[0, 0]) % p
            if w:
                for j, x in enumerate(b):
                    S[j, i - 1] = S.get((j, i - 1), 0) - w * inv * x
        return {key: v % p for key, v in S.items() if v % p}

    J = eliminate(F)
    if any(abs(i - j) > 1 for i, j in J):
        raise ArithmeticError("expected tridiagonal J")
    rows = [[] for _ in range(N)]
    for (j, i), v in J.items():
        rows[i].append((j, v))
    A1 = evalmat(A1)
    A2 = evalmat(A2)
    A2.setdefault((0, 0), 0)
    shifts = (
        {(j, 0): c * t * inv * inv % p for j, t in enumerate(b)},
        eliminate(A1),
        eliminate(A2),
    )
    # R = det(I-tJ) exp(H). L is the coefficient of X in the bracket.
    R = [1]
    dlog = [0]
    bracket = [1] + [0] * D
    bracket[1] -= A1[0, 0]
    if D >= 2:
        bracket[2] += a * at(tr3) - A2[0, 0]
    G = [[int(i == j) for j in range(N)] for i in range(N)]
    for l in range(1, D + 1):
        for h, M in enumerate(shifts):
            if l + h <= D:
                val = sum(G[i][j] * v for (i, j), v in M.items()) % p
                bracket[l + h] += a * val * (1 if h else -1)
        if l < D:
            bracket[l + 1] -= a * at(H1[l])
        nxt = []
        for r in rows:
            if len(r) == 3:
                (i, x), (j, y), (k, z) = r
                nxt.append(
                    [(x * t + y * u + z * v) % p for t, u, v in zip(G[i], G[j], G[k])]
                )
            else:
                nxt.append([sum(q * G[i][j] for i, q in r) % p for j in range(N)])
        G = nxt
        dlog.append((l * at(H[l]) - sum(G[i][i] for i in range(N))) % p)
        R.append(sum(dlog[j] * R[l - j] for j in range(1, l + 1)) * pow(l, -1, p) % p)
    return [(0, 1)] + [
        (
            (-a * R[l - 1]) % p,
            sum(R[l - j] * (bracket[j] % p) for j in range(l + 1)) % p,
        )
        for l in range(1, D + 1)
    ]


def two_layers(D, Y, n=85, p=P):
    if D < 1 or n <= max(9, (2 * D + 1) ** 2 // D) or gcd(n, 6) != 1:
        raise ValueError("n must be coprime to six and large enough")
    w = powers(n, p)
    A, A1, A2, tr3 = columns(n, Y)
    H, H1 = scalar_terms(n, D, Y, A, A1, p)
    B = []
    for h in range(n):
        W = [w[(j * h) % n] for j in range(n)]
        B.append(mode(D, n, p, W, A, A1, A2, tr3, H, H1))
    out = {}
    ni = pow(n, -1, p)
    for d in range(1, D + 1):
        for j in range(n):
            vals = tuple(
                sum(w[-(h * j) % n] * b[d][q] for h, b in enumerate(B)) * ni % p
                for q in (0, 1)
            )
            if j <= d:
                out[d - j, j] = vals
            elif any(vals):
                raise ArithmeticError(("unexpected support", d, j, vals))
    assert all(out[j, i] == v for (i, j), v in out.items())
    return out


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("D", type=int)
    ap.add_argument("--y", type=int, default=2)
    ap.add_argument("--n", type=int, default=85)
    ap.add_argument("--p", type=int, default=P)
    a = ap.parse_args()
    start = perf_counter()
    ans = two_layers(a.D, a.y, a.n, a.p)
    print("elapsed", round(perf_counter() - start, 3))
    for i, j in sorted(ans, key=lambda t: (sum(t), t[1])):
        if i >= j:
            print(i, j, *[v if v <= a.p // 2 else v - a.p for v in ans[i, j]])
