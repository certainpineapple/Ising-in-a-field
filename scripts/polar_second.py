"""Two highest Laurent coefficients of every loop pressure row at q>=3."""

from collections import defaultdict
from functools import lru_cache
from math import gcd
from resonance_chain import primitive
from pathlib import Path
from spin_cost import load_mod

TABLE = Path(__file__).resolve().parents[1] / "data" / "polar12mod.json"


def read_polar(path=TABLE):
    return load_mod(path, prime=65521)


def endpoint(q, r, w, p):
    def u(k):
        t = pow(r, k, p)
        return t * pow(1 - t, -1, p) % p

    def L(k):
        return (1 + 2 * u(k)) % p

    A = pow(1 - r, q, p) * pow(q, -2, p) % p
    t = (u(1) - sum(k * L(k) for k in range(1, q)) * pow(q, -1, p)) % p
    v = (r - 1) * pow(r + 1, -1, p) % p
    diag = (2 * (q - 2) * pow(v, -1, p) + w * (q * u(1) - t)) % p
    side = (t - u(1) + L(2) * pow(2, -1, p)) % p
    out = {tuple(range(q)): diag}
    for a in range(1, q):
        S = tuple(i for i in range(q + 1) if i != a)
        if a in (1, q - 1):
            out[S] = side
        else:
            out[S] = (
                (1 - r * r)
                * pow((1 - pow(r, a + 1, p)) * (1 - pow(r, 1 - a, p)), -1, p)
                % p
            )
    return A * A * pow(w, q - 2, p) % p, out


def shift(S):
    m = min(S)
    return tuple(sorted(i - m for i in S))


def step(f, w, p):
    g = defaultdict(int)
    for A, v in f.items():
        g[A] += w * v * sum(i + 1 in A for i in A)
        for i in A:
            for j in (i - 1, i + 1):
                if j not in A:
                    g[shift((set(A) - {i}) | {j})] += v
    return {k: v % p for k, v in g.items() if v % p}


def local_apply(A, i, c, p):
    """Action of C_i C_(i+1), input frozenset of occupied sites."""
    x, y = i in A, i + 1 in A
    yield A ^ {i, i + 1}, 1
    if x:
        yield A ^ {i + 1}, c
    if y:
        yield A ^ {i}, c
    if x and y:
        yield A, c * c % p


def second(c, r, p):
    half = pow(2, -1, p)
    t = pow(r, 2, p)
    vac = t * pow(1 - t, -1, p) % p
    phi = {
        k: (1 + pow(r, k, p)) * half * pow(1 - pow(r, k, p), -1, p) % p
        for k in (-2, -1, 1, 2)
    }

    @lru_cache(None)
    def stencil(A, k):
        # Rightmost bond at 0, next bond at k. Subtract vacuum locally.
        row = defaultdict(int)
        if k == 0:
            row[A] -= vac
        for B, x in local_apply(A, 0, c, p):
            d = len(B) - len(A)
            factor = (phi.get(d, 0) - half * int(k == 0)) % p
            for C, y in local_apply(B, k, c, p):
                if len(C) == len(A):
                    row[C] += factor * x * y
        return {B: y % p for B, y in row.items() if y % p}

    @lru_cache(None)
    def act(A):
        row = defaultdict(int)
        occ = set(A)
        for i in range(-2, max(A) + 2):
            for k in (-1, 0, 1):
                cells = {0, 1, k, k + 1}
                L = frozenset(j for j in cells if i + j in occ)
                if not L:
                    continue
                for R, v in stencil(L, k).items():
                    target = occ.symmetric_difference({i + j for j in L ^ R})
                    row[shift(target)] += v
        return {B: x % p for B, x in row.items() if x % p}

    def op(f):
        g = defaultdict(int)
        for A, x in f.items():
            for B, y in act(A).items():
                g[B] += x * y
        return {B: x % p for B, x in g.items() if x % p}

    return op


def poles(q, r, c, p, limit):
    w = c * c % p
    init = tuple(range(q))
    R2, D = endpoint(q, r, w, p)
    K = second(c, r, p)
    v = [{init: 1}]
    for _ in range(limit):
        v.append(step(v[-1], w, p))
    corrections = [K(X) for X in v[: max(0, limit - 1)]]
    ans = [(R2, None)]
    for d in range(1, limit + 1):
        m = v[d].get(init, 0)
        t = 2 * sum(x * v[d - 1].get(A, 0) for A, x in D.items())
        t -= (d + 1) * pow(2, -1, p) * m
        for i in range(d - 1):
            t += sum(x * corrections[i].get(A, 0) for A, x in v[d - 2 - i].items())
        ans.append((R2 * m % p, R2 * t % p))
    return ans


def extract(N, D, q, b, r, c, p):
    """N is numerator of b*F_b. Return leading and first correction."""
    from axis_recurrence import cyclo
    from axis_poles import divide, value

    e = b - 2 * q + 3
    import numpy as np

    f = (N @ np.array([pow(c, 2 * j, p) for j in range(b - 1)])) % p
    f = f.tolist()
    C = cyclo(q)
    J, rem = divide([1] + [0] * (q - 1) + [-1], C, p)
    assert not rem
    D = D[:]
    for _ in range(e):
        D, rem = divide(D, C, p)
        assert not rem

    def ev(M):
        return value(M, r, p)

    def diff(M):
        return -sum(i * x * pow(r, i, p) for i, x in enumerate(M)) * pow(q, -1, p) % p

    u = pow(ev(J), e, p) * pow(b * ev(D), -1, p) % p
    hi = ev(f) * u % p
    lo = (
        diff(f) * u
        + hi * (e * diff(J) * pow(ev(J), -1, p) - diff(D) * pow(ev(D), -1, p))
    ) % p
    return hi, (lo if e > 1 else None)


def audit(tab, p=65521, g=17, cs=(1, 2, 3), verbose=False):
    from loop_core import den

    hi = lo = 0
    n = max(tab)
    for q in range(3, n // 2 + 2):
        for j in range(1, q // 2 + 1):
            if gcd(j, q) != 1:
                continue
            r = primitive(q, p, g, j)
            for c in cs:
                P = poles(q, r, c, p, n - 2 * q + 2)
                for d, expected in enumerate(P):
                    b = 2 * q - 2 + d
                    actual = extract(tab[b], den(b, p), q, b, r, c, p)
                    if verbose or actual != expected:
                        print((q, j, c, b), expected, actual)
                    assert expected == actual, (q, j, c, b)
                    hi += int(expected[0] == actual[0])
                    if d:
                        lo += int(expected[1] == actual[1])
    return hi, lo


if __name__ == "__main__":
    import argparse
    from spin_cost import export, to_mod
    from loop_core import reconstruct, read

    cli = argparse.ArgumentParser()
    cli.add_argument(
        "--build",
        action="store_true",
        help="Independently regenerate and compare the order-12 file.",
    )
    cli.add_argument("--out", type=Path, default=Path("build") / "polar12mod.json")
    args = cli.parse_args()
    if args.build:
        if args.out.resolve() == TABLE.resolve():
            cli.error("comparison requires a separate output path")
        args.out.parent.mkdir(exist_ok=True, parents=True)
        export(reconstruct(12, 65521, batch=56), 65521, args.out)
        assert args.out.read_bytes() == TABLE.read_bytes()
        print("all order-12 modular rows reproduced")
    tab = read_polar()
    for k, M in to_mod(read(), 65521).items():
        assert (tab[k] == M).all()
    checks = audit(tab, cs=range(1, 12))
    assert checks == (352, 264)
    print("verified (highest, next)", checks)
