"""Two poles coupled to the vacuum. Quantum chain perturbation modulo p."""

from fractions import Fraction as Q
from axis_poles import reconstruct
from axis_walk import residue


def sites(m, k):
    """Resonance subspace of a strip of m rows, k sites per run on average."""
    return [
        s for s in range(1 << m) if s.bit_count() == k * (s & ~(s << 1)).bit_count()
    ]


def quantum(m, k, X, p=None):
    """Sparse matrix of the kinetic part and diagonal energies of the mixing chain."""
    S = sites(m, k)
    index = {s: j for j, s in enumerate(S)}
    size = [s.bit_count() // k for s in S]
    rows = [dict() for s in S]
    if k == 2:
        W = pow(X, -1, p) if p else Q(1, X)
        if p:
            L = lambda t: t * pow(1 - t, -1, p) % p
        else:
            L = lambda t: t / (1 - t)
        weights = [W, X if p else Q(X), pow(X, 3, p) if p else Q(X) ** 3]
        v = [L(x) for x in weights]
        q = 1 + 2 * v[0]
    elif k != 1:
        raise ValueError("k=1 or 2")
    for j, s in enumerate(S):
        if k == 1:
            for r in range(m):
                t = s ^ (1 << r)
                if t in index:
                    rows[j][index[t]] = 1
        else:
            diag = -m * v[0]
            for r in range(m):
                count = int(r > 0 and (s >> (r - 1)) & 1) + ((s >> (r + 1)) & 1)
                diag += -1 - v[count] if s >> r & 1 else v[count]
            if diag:
                rows[j][j] = diag
            for r in range(m - 1):
                t = s ^ (3 << r)
                if t not in index:
                    continue
                # Change a pair or interchange adjacent bits.
                if size[j] != size[index[t]]:
                    val = q
                else:
                    i = int(r > 0 and (s >> (r - 1)) & 1)
                    val = v[i + 1] - v[i]
                rows[j][index[t]] = val
    return size, rows


def top_series(n, m, k, X, p=None):
    """Eigenvalue of -N + h B that starts as zero in the empty state."""
    D, B = quantum(m, k, X, p)
    v = [[1] + [0] * (len(D) - 1)]
    c = [0]
    for i in range(1, n + 1):
        r = [sum(w * v[-1][t] for t, w in a.items()) for a in B]
        c.append(r[0] % p if p else r[0])
        y = [0]
        for j in range(1, len(D)):
            a = r[j] - sum(c[l] * v[i - l][j] for l in range(1, i))
            y.append(a * pow(D[j], -1, p) % p if p else Q(a, D[j]))
        v.append(y)
    return c


def leading(n, k, X, p=None):
    degree = 2 * n if k == 1 else n
    a, b = [top_series(degree, m, k, X, p) for m in (n, n - 1)]
    return [
        (x - y) % p if p else x - y
        for x, y in zip(a[:: 2 if k == 1 else 1], b[:: 2 if k == 1 else 1])
    ]


def check(n, X=11, p=1000003):
    data = reconstruct(n, X, p)
    for k in (1, 2):
        vals = leading(n, k, X, p)
        for b in range(k, n + 1):
            e = 2 * b - 1 if k == 1 else b - 1
            v = residue(data[b], pow(X, -k, p), 1, e, p)
            if v != vals[b]:
                raise ArithmeticError(("exception", k, b, v, vals[b]))
    return n * 2 - 1


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=9)
    a = ap.parse_args()
    print("checked", check(a.n))
    for k in (1, 2):
        print("k", k, leading(min(a.n, 8), k, 3))
