"""Independent check at d=3m: include singleton-only diagonal words and the first winding defect."""

from five_independent import returns, marked
from math import comb
from time import perf_counter
from pathlib import Path
from argparse import ArgumentParser
import json


def count_top(m, diag, verbose=False):
    D = 3 * m
    bits = comb(4 * m * m, D).bit_length() + 4
    stride = (2 * D + 1) * bits
    t = perf_counter()
    B, C = returns(m, D, diag, bits)
    if verbose:
        print("returns", diag, round(perf_counter() - t, 2), flush=True)
    T = [0]
    mod = (1 << ((D + 1) * stride)) - 1
    for h in range(1, 4 * m + 1):
        T.append((h * B[h] + sum(B[j] * T[h - j] for j in range(1, h))) & mod)
    reduced = (1 << ((m + 1) * stride)) - 1
    Q = [[0] * m]
    for h in range(1, 2 * m + 1):
        q = [h * x for x in C[h]] if h < len(C) else [0] * m
        for j in range(1, min(h, len(C))):
            for i, x in enumerate(C[j]):
                if x:
                    for k, y in enumerate(Q[h - j]):
                        if y:
                            q[(i + k) % m] += x * y
        Q.append([x & reduced for x in q])
    T[2 * m] += m * (Q[2 * m][0] << (2 * m * stride))
    if diag:
        # A singleton goes straight or one place to the left with weight Y.
        # Each of the other m-2 possibilities has weight Y^2.
        q = [0] * m
        q[0] = 1
        for _ in range(3 * m):
            q = [
                sum(
                    q[i] << (bits if (i - j) % m in (0, 1) else 2 * bits)
                    for i in range(m)
                )
                for j in range(m)
            ]
        T[3 * m] += m * (q[0] << (3 * m * stride))
    mask = (1 << bits) - 1
    for h in (2 * m, 3 * m, 4 * m) if diag else (2 * m, 4 * m):
        rows = []
        for i in range(D + 1):
            row = [(T[h] >> (i * stride + j * bits)) & mask for j in range(2 * i + 1)]
            if sum(row) != comb(m * h, i):
                raise ArithmeticError(("trace", diag, h, i))
            rows.append(row)
        yield h // m, rows


def compute(m, verbose=False):
    if type(m) != int or m < 3:
        raise ValueError("width must be at least 3")
    D = 3 * m
    out = [[0] * (2 * i + 1) for i in range(D + 1)]
    for diag in (False, True):
        weights = {2: -1, 3: -2, 4: 4} if diag else {2: 2, 4: -2}
        for j, Z in count_top(m, diag, verbose):
            V = marked(Z)
            for i, row in enumerate(V):
                for e, v in enumerate(row):
                    b, r = divmod(v, m * m * j)
                    if r:
                        raise ArithmeticError("translation")
                    out[i][e] += weights[j] * b
    # D*b_m from the five-torus identity. b_m is the leading coefficient of p-J_m.
    for c, s, k in ((4 * D + 4, D, D), (2 * D * (m - 1) ** 2, D - 1, D + 1)):
        for j in range(k + 1):
            out[D][s + j] += c * (-1) ** j * comb(k, j)
    return out


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("width", type=int)
    ap.add_argument("--table", type=Path)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    t = perf_counter()
    v = compute(a.width, True)
    if a.out:
        a.out.write_text(json.dumps(v, separators=(",", ":")) + "\n", "utf8")
    print("degree", len(v) - 1, "elapsed", round(perf_counter() - t, 2))
    if a.table:
        rows = json.loads(a.table.read_text("utf8"))["rows"]
        if v != rows[: len(v)]:
            raise ArithmeticError(
                [d for d in range(len(v)) if d >= len(rows) or rows[d] != v[d]]
            )
        print("independent two-variable series matches including first correction")
