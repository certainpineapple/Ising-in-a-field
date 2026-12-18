"""Independent pressure series via five square/diagonal tori.
No helical cylinders, spectral inequalities or square-window projection.
Count returns to empty or singleton rows, discarding only degrees > D.
All coefficients use integer arithmetic. Standard library only.
"""

from math import comb
from argparse import ArgumentParser
from pathlib import Path
from time import perf_counter
import json


def layer_ops(m, diag, bits, stride, cap):
    size = 1 << m
    pairs = [[(i, i + 2**k) for i in range(size) if not i & (1 << k)] for k in range(m)]
    # Upper half of each pair (a 1) is the only output paying field activity.
    # In the diagonal case column j reads old bits j and j+1.
    if diag:

        def step(vec):
            total = [0] * size
            for first in (0, 1):
                z = [vec[i] if (i & 1) == first else 0 for i in range(size)]
                for k, part in enumerate(pairs):
                    for i, j in part:
                        a, b = z[i], z[j]
                        other = (i >> (k + 1)) & 1 if k + 1 < m else first
                        off = stride if other else stride + bits
                        z[i] = a + b
                        z[j] = (((a << bits) + b) << off) & cap
                total = [x + y for x, y in zip(total, z)]
            return total
    else:
        runs = [
            (x & ~((x >> 1) | ((x & 1) << (m - 1)))).bit_count() for x in range(size)
        ]

        def step(vec):
            z = vec[:]
            for part in pairs:
                for i, j in part:
                    a, b = z[i], z[j]
                    z[i] = a + b
                    z[j] = (((a << bits) + b) << stride) & cap
            return [(v << (k * bits)) & cap for v, k in zip(z, runs)]

    return step


def returns(m, D, diag, bits):
    stride = (2 * D + 1) * bits
    H = 4 * m
    # B_s counts first returns to the empty state. Every intermediate
    # row has activity at least one, so s<=D+1.
    cap = (1 << ((D + 1) * stride)) - 1
    step = layer_ops(m, diag, bits, stride, cap)
    vec = [0] * (1 << m)
    vec[0] = 1
    B = [0] * (H + 1)
    for s in range(1, min(H, D + 1) + 1):
        vec = step(vec)
        B[s] = vec[0]
        vec[0] = 0
    del vec, step
    # C_s(x) counts returns from the singleton at 0 to that at x,
    # with all intermediate rows having at least two marked sites.
    # Remove one power of X per time step. The excess is at most D-2m.
    R = D - 2 * m
    if R < 0:
        return B, None
    vec = [0] * (1 << m)
    vec[1] = 1
    C = [[0] * m for _ in range(R + 2)]
    for s in range(1, R + 2):
        cap = (1 << ((s + R + 1) * stride)) - 1
        step = layer_ops(m, diag, bits, stride, cap)
        vec = step(vec)
        vec[0] = 0
        for j in range(m):
            C[s][j] = vec[1 << j] >> (s * stride)
            vec[1 << j] = 0
    return B, C


def count(m, D, diag, verbose=False):
    if m < 3 or not 2 * m <= D < 3 * m:
        raise ValueError("need 2m <= D < 3m and m >= 3")
    start = perf_counter()
    bits = comb(4 * m * m, D).bit_length() + 4
    stride = (2 * D + 1) * bits
    cap = (1 << ((D + 1) * stride)) - 1
    B, C = returns(m, D, diag, bits)
    if verbose:
        print("returns", diag, round(perf_counter() - start, 2), flush=True)
    T = [0]
    for h in range(1, 4 * m + 1):
        T.append((h * B[h] + sum(B[j] * T[h - j] for j in range(1, h))) & cap)
    R = D - 2 * m
    # Circulant convolution. Degree in Y at total activity d is at most 2d.
    Q = [[0] * m]
    clip = (1 << ((R + 1) * stride)) - 1
    for h in range(1, 2 * m + 1):
        q = [h * x for x in C[h]] if h < len(C) else [0] * m
        for j in range(1, min(h, len(C))):
            for p, v in enumerate(C[j]):
                if v:
                    for r, u in enumerate(Q[h - j]):
                        if u:
                            q[(p + r) % m] += v * u
        Q.append([x & clip for x in q])
    T[2 * m] += m * (Q[2 * m][0] << (2 * m * stride))
    if verbose:
        print("traces", diag, round(perf_counter() - start, 2), flush=True)
    mask = (1 << bits) - 1
    ans = {}
    for h in (2 * m, 3 * m, 4 * m) if diag else (2 * m, 4 * m):
        t = T[h]
        rows = []
        for i in range(D + 1):
            row = [(t >> (i * stride + j * bits)) & mask for j in range(2 * i + 1)]
            if sum(row) != comb(m * h, i):
                raise ArithmeticError(
                    ("trace unweighted", h, i, sum(row), comb(m * h, i))
                )
            rows.append(row)
        ans[h // m] = rows
    return ans


def marked(V):
    # Coefficients of X times the logarithmic derivative.
    H = [[0]]
    for i in range(1, len(V)):
        row = [i * x for x in V[i]]
        for j in range(1, i):
            for a, u in enumerate(H[j]):
                if u:
                    for b, v in enumerate(V[i - j]):
                        if v:
                            row[a + b] -= u * v
        H.append(row)
    return H


def five(m, D, verbose=False):
    out = [[0] * (2 * i + 1) for i in range(D + 1)]
    for diag in [False, True]:
        Z = count(m, D, diag, verbose)
        weights = {2: -1, 3: -2, 4: 4} if diag else {2: 2, 4: -2}
        for h, w in weights.items():
            V = marked(Z[h])
            n = m * m * h
            for i, row in enumerate(V):
                for j, v in enumerate(row):
                    q, r = divmod(v, n)
                    if r:
                        raise ArithmeticError(("translation", i, j))
                    out[i][j] += q * w
    return out


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("width", type=int)
    p.add_argument("--D", type=int)
    p.add_argument("--table", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    D = args.D or 3 * args.width - 1
    data = five(args.width, D, True)
    if args.out:
        args.out.write_text(
            json.dumps(data, separators=(",", ":")) + "\n", encoding="utf8"
        )
    if args.table:
        tab = json.loads(args.table.read_text(encoding="utf8"))["rows"][: D + 1]
        if tab != data:
            raise ArithmeticError(
                (
                    "table mismatch",
                    [i for i in range(min(len(tab), len(data))) if tab[i] != data[i]],
                )
            )
        print("independent two-variable series matches to degree", D, flush=True)
