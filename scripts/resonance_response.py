"""Directional field responses at arbitrary order.
Integer rectangular enumeration is independent of the resonance amplitudes.
"""

import json
from fractions import Fraction as F
from math import factorial, comb, gcd
from pathlib import Path
import numpy as np
from spin_physical import boxes
from spin_refine import quotient
from spin_cost import frequency
from loop_core import droplet
from resonance_chain import primitive, weight
from axis_recurrence import cyclo
from axis_poles import value


TABLE = Path(__file__).resolve().parents[1] / "data" / "responses10.json"


def exponent(b, j, q, parity=True):
    if q == 1:
        return b + 2 * j - 1
    if q == 2:
        return max(0, b - 1 - 2 * (b % 2))
    m = min(q - 2, j)
    n = frequency(q, m)
    if n is None or b < n:
        return 0
    d = b - n
    return d + 1 + j - m - int(parity and d % 2 and (q % 2 == 0 or d < q))


def denominator(b, j):
    D = np.array([1], dtype=object)
    for q in range(1, b // 2 + 2):
        for _ in range(exponent(b, j, q)):
            D = np.convolve(D, np.array(cyclo(q), dtype=object))
    return D.tolist()


def logs(a, b, P):
    """Return [z^(2k)] z*d_z log(P) for every k, z=tanh H."""
    series = []
    for k in range(1, P.shape[2]):
        C = 2 * k * P[:, :, k]
        for ell, Q in enumerate(series, 1):
            for i, j in zip(*np.nonzero(Q)):
                C[i:, j:] -= Q[i, j] * P[: a + 1 - i, : b + 1 - j, k - ell]
        for i in range(a + 1):
            for j in range(b + 1):
                v = C[i, j]
                if v:
                    C[i:, j:] -= v * P[: a + 1 - i, : b + 1 - j, 0]
                    C[i, j] = v
        series.append(C)
    return series


def derivatives(maxj):
    # z'=1-z^2. Output exact derivatives of log cosh(H) and z^(2k)/(2k).
    n = 2 * maxj
    z = [F(0)] * (n + 1)
    for k in range(1, n + 1):
        z[k] = (int(k == 1) - sum(z[i] * z[k - 1 - i] for i in range(k))) / F(k)
    A = np.array([F(1)], dtype=object)
    B = np.convolve(z, z)[: n + 1]
    R = [[z[2 * j - 1] * factorial(2 * j - 1)] for j in range(1, maxj + 1)]
    for k in range(1, maxj + 1):
        A = np.convolve(A, B)[: n + 1]
        for j in range(k, maxj + 1):
            R[j - 1].append(A[2 * j] * factorial(2 * j) / (2 * k))
    assert all(x.denominator == 1 for row in R for x in row)
    return [list(map(int, row)) for row in R]


def table(n, maxj, extra=3, report=False):
    ds = {(j, b): denominator(b, j) for j in range(1, maxj + 1) for b in range(n + 1)}
    a = max((len(x) - 1) // 2 for x in ds.values()) + extra
    if report:
        print("r max", a, "s max", n, "H max", 2 * maxj, flush=True)
    A = boxes(a, n, n + 1, maxj, logs)
    if report:
        print("first height done", flush=True)
    B = boxes(a, n, n, maxj, logs)
    Q = [X - Y for X, Y in zip(A, B)]
    rows = []
    for j, K in enumerate(derivatives(maxj), 1):
        M = sum(x * y for x, y in zip(K[1:], Q))
        M[0, 0] += K[0]
        assert np.array_equal(M[: n + 1], M[: n + 1].T)
        for b in range(n + 1):
            D = ds[j, b]
            d = len(D) - 1
            f = M[:, b]
            v = np.convolve(f, np.array(D, dtype=object)).tolist()
            N = v[: d // 2 + 1]
            N += N[: (d + 1) // 2][::-1]
            assert (N + [0] * (a + 1))[: a + 1] == v[: a + 1], (b, j, d)
            rows.append(dict(j=j, b=b, N=N, D=D))
    return dict(
        n=n, a=a, maxj=maxj, definition="[s^b] d_H^(2j) p(r,s,0) = N(r)/D(r)", rows=rows
    )


def verify(rows, p=65521, g=17):
    count = leading = 0
    gaps = []
    for (j, b), (N, D) in rows.items():
        assert D == denominator(b, j)
        for q in range(3, b // 2 + 2):
            e = exponent(b, j, q, False)
            if not e:
                continue
            m = min(j, q - 2)
            d = b - frequency(q, m)
            moves = droplet(q, d, 0)[-1]
            if exponent(b, j, q) < e:
                assert moves == 0
                continue
            assert moves > 0
            S = D
            C = cyclo(q)
            T = quotient([1] + [0] * (q - 1) + [-1], C)
            for _ in range(e):
                S = quotient(S, C)
            assert S is not None and quotient(N, C) is None
            leading += 1
            for k in range(1, q):
                if gcd(k, q) != 1:
                    continue
                r = primitive(q, p, g, k)
                actual = (
                    value(N, r, p)
                    * pow(value(T, r, p), e, p)
                    * pow(value(S, r, p), -1, p)
                    % p
                )
                w = weight(q, m, r, p, False)
                mult = pow(q * (r + 1) * pow(r - 1, -1, p), j - m, p)
                expected = (
                    factorial(2 * j) * w * moves * comb(d + j - m, j - m) * mult % p
                )
                assert actual == expected, (q, j, b, k, actual, expected)
                count += 1
        for q in range(1, b // 2 + 2):
            if exponent(b, j, q) and quotient(N, cyclo(q)) is not None:
                gaps.append((b, j, q))
    return count, leading, gaps


if __name__ == "__main__":
    import argparse
    from spin_physical import read

    cli = argparse.ArgumentParser()
    cli.add_argument("--build", type=int)
    cli.add_argument("--maxj", type=int, default=5)
    cli.add_argument("--out", type=Path, default=Path("build") / "responses10.json")
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if args.check and not args.build:
        cli.error("--check requires --build 10")
    if args.build:
        if args.check and args.out.resolve() == TABLE.resolve():
            cli.error("choose a different comparison path")
        args.out.parent.mkdir(parents=True, exist_ok=True)
        result = table(args.build, args.maxj, report=True)
        args.out.write_bytes(
            (json.dumps(result, separators=(",", ":")) + "\n").encode("ascii")
        )
        if args.check:
            assert args.out.read_bytes() == TABLE.read_bytes()
            print("matched entire table")
    rows = read(args.out if args.build else TABLE)
    compare = read()
    common = 0
    for key, (N, D) in rows.items():
        if key not in compare:
            continue
        A, B = compare[key]
        assert (
            np.convolve(np.array(N, dtype=object), B).tolist()
            == np.convolve(np.array(A, dtype=object), D).tolist()
        )
        common += 1
    result = verify(rows)
    print(
        "rows",
        len(rows),
        "cross-products",
        common,
        "root values, triples, cancellations",
        result,
    )
    if not args.build or args.check:
        assert (
            len(rows) == 55
            and common == 22
            and result == (116, 51, [(5, 1, 3), (7, 2, 4), (9, 3, 5)])
        )
