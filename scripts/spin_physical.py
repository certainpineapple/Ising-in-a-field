"""Physical susceptibility and fourth response at zero field."""

import argparse
import json
from pathlib import Path
from spin_cost import frequency
from axis_recurrence import cyclo
import numpy as np
from math import comb


def physical_order(b, j, q):
    if q == 1:
        return b + 2 * j - 1
    if q == 2:
        return max(0, b - 1)
    if b == 0:
        return 0
    # For j=1,2 only. At odd q=3 frequency(q,1)=4.
    if j == 2 and q == 3:
        return max(0, b - 2) if b >= 4 else 0
    if j not in (1, 2):
        raise ValueError(j)
    initial = frequency(q, j)
    if initial is None or b < initial:
        return 0
    d = b - initial
    return d + 1 - int(d % 2 and (q % 2 == 0 or d < q))


def denominator(b, j):
    D = [1]
    for q in range(1, b // 2 + 3):
        for _ in range(physical_order(b, j, q)):
            d = [0] * (len(D) + len(cyclo(q)) - 1)
            for i, x in enumerate(D):
                for l, y in enumerate(cyclo(q)):
                    d[i + l] += x * y
            D = d
    return D


def pressure(a, b, P):
    # P[l,i,k] counts high-T subsets with 2k spin sources.
    def mul(A, B):
        C = np.zeros_like(A)
        for i, j in zip(*np.nonzero(A)):
            C[i:, j:] += A[i, j] * B[: a + 1 - i, : b + 1 - j]
        return C

    def divide(G):
        R = G.copy()
        for i in range(a + 1):
            for j in range(b + 1):
                v = R[i, j]
                if v:
                    R[i:, j:] -= v * P[: a + 1 - i, : b + 1 - j, 0]
                    R[i, j] = v
        return R

    A = divide(P[:, :, 1])
    B = 2 * divide(P[:, :, 2]) - mul(A, A)
    return 2 * A, 12 * B - 16 * A


def boxes(a, b, m, maxj=2, transform=pressure):
    # Columns of horizontal bits; pack powers of r into different bit ranges.
    L = a + 1
    cap = sum(comb(m * L, j) for j in range(2 * maxj + 1)) * sum(
        comb((m - 1) * L, j) for j in range(b + 1)
    )
    bits = cap.bit_length()
    mask = (1 << (bits * (a + 1))) - 1
    shifts = [i.bit_count() * bits for i in range(1 << m)]
    v = np.zeros((1 << m, b + 1, 2 * maxj + 1), dtype=object)
    v[0, 0, 0] = 1
    idx = np.arange(1 << m)
    prev = None
    for l in range(1, L + 1):
        for i in range(m - 1):
            v[:, 1:, :] += v[idx ^ (3 << i), :-1, :]
        for i in range(m):
            v[:, :, 1:] += v[idx ^ (1 << i), :, :-1]
        if l >= L - 1:
            P = np.empty((a + 1, b + 1, maxj + 1), dtype=object)
            for j in range(b + 1):
                for k in range(maxj + 1):
                    x = v[0, j, k * 2]
                    for i in range(a + 1):
                        P[i, j, k] = x & ((1 << bits) - 1)
                        x >>= bits
            cur = transform(a, b, P)
            if prev is not None:
                return tuple(x - y for x, y in zip(cur, prev))
            prev = cur
        if l < L:
            for i, k in enumerate(shifts):
                if k:
                    v[i] = (v[i] << k) & mask
    raise ValueError("nonpositive a")


def coefficients(a, b):
    A = boxes(a, b, b + 1)
    B = boxes(a, b, b)
    X, Y = A[0] - B[0], A[1] - B[1]
    X[0, 0] = 1
    Y[0, 0] = -2
    return X, Y


def build(n, extra=3, report=False):
    mx = max((len(denominator(b, j)) - 1) // 2 for b in range(n + 1) for j in (1, 2))
    a = mx + extra
    X, Y = coefficients(a, n)
    assert np.array_equal(X[: n + 1], X[: n + 1].T)
    assert np.array_equal(Y[: n + 1], Y[: n + 1].T)
    out = []
    for j, M in [(1, X), (2, Y)]:
        for b in range(n + 1):
            D = denominator(b, j)
            d = len(D) - 1
            f = M[:, b].tolist()
            N = [sum(x * y for x, y in zip(D, f[i::-1])) for i in range(d // 2 + 1)]
            N += N[: (d + 1) // 2][::-1]
            # Restore row from first half only, use extra powers as checks.
            u = []
            for i in range(a + 1):
                h = N[i] if i <= d else 0
                u.append(h - sum(x * y for x, y in zip(D[1:], u[::-1])))
            assert u == f, (b, j, [i for i in range(a + 1) if u[i] != f[i]])
            if report:
                print(j, b, "degree", d, "peak", max(map(abs, N)), flush=True)
            out.append(dict(j=j, b=b, N=N, D=D))
    return dict(n=n, a=a, definition="[s^b] d_H^(2j) p(r,s,0) = N(r)/D(r)", rows=out)


TABLE = Path(__file__).resolve().parents[1] / "data" / "spin12.json"


def read(path=TABLE):
    table = json.loads(Path(path).read_text("ascii"))
    return {(t["j"], t["b"]): (t["N"], t["D"]) for t in table["rows"]}


def isotropic(table, n, j):
    out = [0] * (2 * n + 2)
    for b in range(n + 1):
        N, D = table[j, b]
        v = []
        for a in range(2 * n + 2 - b):
            v.append(
                (N[a] if a < len(N) else 0) - sum(x * y for x, y in zip(D[1:], v[::-1]))
            )
            if a >= b:
                out[a + b] += (2 if a > b else 1) * v[-1]
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--build", type=int)
    cli.add_argument("--out", type=Path, default=Path("build") / "spin12.json")
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--extra", type=int, default=3)
    opt = cli.parse_args()
    if opt.check and not opt.build:
        cli.error("--check requires --build 12")
    if opt.build:
        if opt.check and opt.out.resolve() == TABLE.resolve():
            cli.error("choose a distinct comparison path")
        opt.out.parent.mkdir(parents=True, exist_ok=True)
        obj = build(opt.build, opt.extra, True)
        opt.out.write_bytes(
            (json.dumps(obj, separators=(",", ":")) + "\n").encode("ascii")
        )
        if opt.check:
            assert opt.out.read_bytes() == TABLE.read_bytes()
            print("reconstructed rational functions match")
    table = read(opt.out if opt.build else TABLE)
    n = max(b for j, b in table)
    for j in (1, 2):
        print("isotropic", 2 * j, isotropic(table, n, j))
