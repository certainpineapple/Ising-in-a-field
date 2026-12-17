"""Independent finite-strip Laurent coefficients, weighted by the field cost.
Set r=rho*(1+z), t=z*y, tanh H=a*t^(h*h), vertical tanh K=t.
"""

import numpy as np
from math import comb
from collections import defaultdict
from resonance_gap import marked
from resonance_chain import primitive
from spin_cost import cost


def walk(q, m, n):
    """Unnormalized walks in an m-row strip, counted from all contiguous blocks."""
    f = {tuple(range(i, i + q)): 1 for i in range(m - q + 1)}
    for _ in range(n):
        g = defaultdict(int)
        for A, w in f.items():
            for i, a in enumerate(A):
                for j in (a - 1, a + 1):
                    if j in A or j < 0 or j >= m:
                        continue
                    g[A[:i] + (j,) + A[i + 1 :]] += w
        f = g
    main = sum(f.get(tuple(range(i, i + q)), 0) for i in range(m - q + 1))
    holes = [
        sum(
            f.get(tuple(x for x in range(i, i + q + 1) if x != i + a), 0)
            for i in range(m - q)
        )
        for a in range(q + 1)
    ]
    return main, holes


def weighted(q, m, h, r, p, a, extra):
    if not q <= m < 2 * q:
        raise ValueError((q, m))
    size = 1 << m
    ix = np.arange(size)
    wt = [i.bit_count() for i in range(size)]
    L = 1 + (h + 1) * (q - 2)
    n = 2 * L + extra
    zmax = 2 * L + 1
    assert (m + n + zmax) * p * p < 2**59
    D = np.array(
        [
            [pow(r, k, p) * comb(k, i) % p for k in range(m + 1)]
            for i in range(zmax + 1)
        ],
        np.int64,
    )
    A = (-D.copy()) % p
    A[0] = (A[0] + 1) % p
    A[0, 0] = 1
    A[:-1, q] = A[1:, q].copy()
    inv = np.zeros((zmax, m + 1), np.int64)
    inv[0] = [pow(int(x), -1, p) for x in A[0]]
    for i in range(1, zmax):
        inv[i] = -np.sum(A[1 : i + 1] * inv[i - 1 :: -1], axis=0) % p * inv[0] % p
    D, inv = D[:, wt], inv[:, wt]
    full = np.array(wt) == q

    def mul(pol, v):
        out = np.zeros_like(v)
        for i, s in enumerate(pol[: len(v)]):
            out[i:] += s * v[: len(v) - i]
        return out % p

    gates = [(1, 1, ix ^ (3 << i)) for i in range(m - 1)]
    gates += [(h * h, a, ix ^ (1 << i)) for i in range(m)]
    init = np.zeros((zmax + 1, size), np.int64)
    init[0, 0] = 1
    states = [init]
    history = [[init] for _ in gates]
    lam = [None]
    logs = [None]
    for b in range(1, n + 1):
        u = np.zeros_like(init)
        fresh = []
        for k, (degree, w, index) in enumerate(gates):
            fresh.append(u)
            if b >= degree:
                v = u.copy()
                v[degree:] = (
                    u[degree:] + w * history[k][b - degree][:-degree, index]
                ) % p
                u = v
                history[k][b - degree] = None
        lam.append(u[:, 0, None].copy())
        log = b * lam[b]
        for j in range(1, b):
            log -= mul(lam[j], logs[b - j])
        logs.append(log % p)
        if b == n:
            break
        z = mul(D, u)
        z[:, 0] = 0
        for j in range(1, b):
            z -= mul(lam[j], states[b - j])
        z %= p
        assert not np.any(z[0])
        z[:-1, full] = z[1:, full].copy()
        v = mul(inv, z[:-1])
        v = np.vstack([v, np.zeros((1, size), np.int64)])
        states.append(v)
        for k, t in enumerate(fresh):
            history[k].append((v + t) % p)
    out = []
    for d in range(extra + 1):
        b = 2 * L + d
        # delta=1-r^q=-q*z+O(z^2); compare a lower pole only if the top is zero.
        vals = logs[b][:, 0] * pow(b, -1, p) % p
        assert not np.any(vals[: 2 * L - 1])
        top = int(vals[2 * L - 1]) * pow(-q, d + 1, p) % p
        lower = int(vals[2 * L]) * pow(-q, d, p) % p if not top else None
        out.append((top, lower))
    return out


def check(q, m, h, extra=6, a=7, j=1, p=65521, g=17, verbose=False):
    r = primitive(q, p, g, j)
    L = 1 + (h + 1) * (q - 2)
    actual = weighted(q, m, h, r, p, a, extra)
    cnt = pos = 0
    for d, (hi, lo) in enumerate(actual):
        main, _ = walk(q, m, d)
        z = [0] * (q + 1) if d == 0 else walk(q, m, d - 1)[1]
        total = mark = 0
        for l in range(q % 2 or 2, q - 1, 2):
            if cost(q, l) + l * h * h == L:
                s, t = marked(q, l, r, p, z)
                total += s * pow(a, l, p)
                mark += t * pow(a, l, p)
        upper = total**2 * main % p
        lower = 2 * total * mark % p
        if verbose:
            print(q, m, h, d, upper, hi, lower, lo)
        assert upper == hi, (q, m, h, d, upper, hi)
        if d % 2 and (q % 2 == 0 or d < q):
            assert lower == lo, (q, m, h, d, lower, lo)
            cnt += 1
            pos += int(lower != 0)
    return len(actual), cnt, pos


def validate():
    cases = [(q, q + 1, 1, 7) for q in range(3, 11)]
    cases.extend(
        [
            (4, 6, 1, 9),
            (5, 7, 1, 7),
            (6, 8, 1, 7),
            (8, 10, 1, 9),
            (8, 9, 2, 9),
            (9, 10, 2, 7),
            (10, 11, 2, 7),
        ]
    )
    total = np.zeros(3, dtype=int)
    for q, m, h, d in cases:
        total += check(q, m, h, d)
    return tuple(map(int, total))


if __name__ == "__main__":
    counts = validate()
    assert counts == (126, 55, 35)
    print("upper, lower, lower nonzero", counts)
