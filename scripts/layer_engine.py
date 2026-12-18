"""Local solution for any fixed layer. No single-particle root or long period.
Coefficients are computed modulo p. Intended for exact polynomial interpolation.
"""

from collections import defaultdict
from functools import lru_cache
from math import comb
from box_pressure import orbit
from box_strips import cylinder
from corner_poles import base_series, evaluate
from centered_paths import paths, split
from layer_algebra import prod

PRIME = 2**1279 - 1


@lru_cache(None)
def short_polys(J):
    m = max(2, (3 * J + 1) // 2)
    N = 3 * J + 1
    return (
        m,
        N,
        {(a, b): cylinder(a, b, N) for a in range(1, m + 1) for b in range(a + 1)},
    )


def seed(J, y, p):
    # Outside the square the first possible Phi term has degree >=N.
    # The corner inside first appears at degree 4m-1 > N.
    m, N, tab = short_polys(J)
    cyl = {k: [evaluate(r, y, p) for r in t] for k, t in tab.items()}
    _, phi, errors = base_series(m, N, cyl, y, p, False)
    if any(errors.values()):
        raise ArithmeticError("small square mismatch")
    out = defaultdict(dict)
    for n, row in enumerate(phi):
        for v, c in row.items():
            for a, b in orbit(v):
                d = a + b
                j = n - 2 * d + 1
                if 0 <= j <= J and d <= j + 1:
                    out[j, d][b - a] = c
    return dict(out)


def prepare(J, y, p=PRIME):
    if J < 1 or y % p in (0, 1):
        raise ValueError("positive grade and nonsingular temperature needed")
    return paths(J, y, p), seed(J, y, p)


def boundary(J, N, L, V, p):
    """Finite corner determinant. Work on the line, then reflect at zero."""
    w = J + 2
    g = [[{} for _ in range(N + 1)] for _ in range(J + 1)]
    g[0][0][0] = 1
    for t in range(1, N + 1):
        z = [defaultdict(int) for _ in range(J + 1)]
        for (q, l, d), v in L.items():
            if l > t:
                continue
            for j in range(q, J + 1):
                row = z[j]
                for k, c in g[j - q][t - l].items():
                    row[k + d] -= v * c
        for j, row in enumerate(z):
            g[j][t] = {i: a % p for i, a in row.items() if a % p}
    W = defaultdict(lambda: [0] * (N + 1))
    for i in range(w):
        W[i, i, 0][0] = 1
    for (q, l, h, k), v in V.items():
        if l > N:
            continue
        if k == 0:
            W[0, h, q][l] += v
            continue
        for i in range(1, w):
            for j in range(q, J + 1):
                a = W[i, h, j]
                for t in range(l, N + 1):
                    gv = g[j - q][t - l]
                    a[t] += v * (gv.get(i - k, 0) - gv.get(i + k, 0))
    W = {key: [a % p for a in b] for key, b in W.items() if any(a % p for a in b)}
    vals = {(0, 0): [1]}
    for h in range(w):
        z = defaultdict(lambda: [0] * (N + 1))
        for (mask, r), A in vals.items():
            if not any(A):
                continue
            for i in range(w):
                if mask >> i & 1:
                    continue
                sign = (-1) ** ((mask >> i).bit_count())
                for q in range(J + 1 - r):
                    a = W.get((i, h, q))
                    if a is None:
                        continue
                    c = z[mask | 1 << i, r + q]
                    for k, v in enumerate(prod(A, a, N, p)):
                        c[k] += sign * v
        vals = {key: [c % p for c in a] for key, a in z.items()}
    return [vals.get(((1 << w) - 1, q), [0] * (N + 1)) for q in range(J + 1)]


def scalar(J, N, L, p):
    """(L(t,-2) L(t,2))^(-1/4) from its logarithmic derivative."""
    A, B = defaultdict(int), defaultdict(int)
    A[0, 0] = B[0, 0] = 1
    for (q, l, h), v in L.items():
        A[q, l] += v
        B[q, l] += v * (-1) ** abs(h)
    C = defaultdict(int)
    for (q, l), v in A.items():
        for (b, k), a in B.items():
            if q + b <= J and k + l:
                C[q + b, k + l] += v * a
    terms = [(q, l, a % p) for (q, l), a in C.items() if a % p]
    z = [[0] * (N + 1) for _ in range(J + 1)]
    z[0][0] = 1
    for t in range(1, N + 1):
        inv = pow(4 * t, -1, p)
        for j in range(J + 1):
            z[j][t] = (
                -inv
                * sum(
                    (4 * t - 3 * l) * c * z[j - q][t - l]
                    for q, l, c in terms
                    if q <= j and l <= t
                )
                % p
            )
    return z


def core(J, N, y, u, p, raw):
    L, V = split(raw, J, u, p)
    B = boundary(J, N, L, V, p)
    A = scalar(J, N, L, p)
    H = []
    for j in range(J + 1):
        row = [0] * (N + 1)
        for q in range(j + 1):
            a = prod(A[q], B[j - q], N, p)
            for k, c in enumerate(a):
                row[k] = (row[k] + c) % p
        H.append(row)
    assert H[0][0] == 0 and H[0][1] == (-y * (1 - y) * (u + pow(u, -1, p))) % p
    return H


def solve(J, D, y, u, data, p=PRIME, coefficients=False):
    """Return list of dictionaries d -> [t^d] F_j, including negative d."""
    if not u % p or (u * u + 1) % p == 0 or D < J + 1:
        raise ValueError("singular angle or too short")
    raw, seeds = data
    H = core(J, D + (J + 1) // 4, y, u, p, raw)
    inv = pow(H[0][1], -1, p)
    A = [{0: 1}]
    out = []
    for j in range(J + 1):
        low = -(j // 4)
        cur = {d: 0 for d in range(low, D + 1)}
        for b, Z in enumerate(A):
            h = H[j - b]
            for k, v in Z.items():
                for d in range(max(low, k), D + 1):
                    cur[d] += h[d - k] * v
        cur = {d: c % p for d, c in cur.items()}
        if j:
            z = {}
            for k in range(-((j + 1) // 4), j + 1):
                d = k + 1
                val = (
                    sum(v * pow(u, e, p) for e, v in seeds.get((j, d), {}).items()) % p
                )
                c = (val - cur[d]) * inv % p
                if not c:
                    continue
                z[k] = c
                for i in range(d, D + 1):
                    cur[i] = (cur[i] + c * H[0][i - k]) % p
            A.append(z)
        for d in range(low, j + 2):
            if (
                cur[d]
                != sum(v * pow(u, e, p) for e, v in seeds.get((j, d), {}).items()) % p
            ):
                raise ArithmeticError(("matching", j, d))
        out.append(cur)
    return (out, A) if coefficients else out


def saturation(raw, J, y, p):
    """Test the full signed angular distribution, not only the weighted sum."""
    far = J + 2
    free = {(q, l, k - h, e): v for (q, l, h, k, e), v in raw.items() if h == far}
    count = 0
    alpha = y * (1 - y) % p
    gamma = (1 - y) * pow(y, -1, p) % p
    for q in range(J + 1):
        m = q + 1
        tab = defaultdict(int)
        for r in range(0, m + 1):
            e = 2 * r - m
            d = abs(e)
            h = (m + d) // 2
            direct = comb(m, r) * d // m
            if direct:
                tab[d, h, h, e] += direct
            tab[d + 1, h, h + 1, e] += comb(m, r) - direct
        for l in range(1, m + 1):
            for h in range(1, q + 2):
                k = q + l + 1 - h
                if k < 1:
                    continue
                for e in range(-2 * m - 1, 2 * m + 2):
                    found = (
                        raw.get((q, l, h, k, e), 0) - free.get((q, l, k - h, e), 0)
                    ) % p
                    expected = -gamma * pow(alpha, q + 2 * l, p) * tab[l, h, k, e] % p
                    if found != expected:
                        raise ArithmeticError((q, l, h, k, e, found, expected))
                    count += int(bool(found))
    return count
