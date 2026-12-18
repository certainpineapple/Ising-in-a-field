"""Recover the planar high-field coefficients using the two-variable determinant.
The spatial input has max(|a|,|b|)<=m. Only the standard library is used.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from time import perf_counter
from box_strips import batch, horner, polybase, decode


def orders(m):
    if type(m) is not int or m < 2:
        raise ValueError("width must be an integer >=2")
    L = (m + 1) // 3
    first = min(4 * m - L, 3 * m + 2 * L)
    assert first == 11 * m // 3 and 4 * L - 1 < 2 * m
    return L, first


def key(a, b):
    a, b = abs(a), abs(b)
    return (a, b) if a >= b else (b, a)


@lru_cache(None)
def orbit(v):
    a, b = v
    return tuple(
        sorted({(i, j) for x, y in ((a, b), (b, a)) for i in (x, -x) for j in (y, -y)})
    )


@lru_cache(None)
def spatial(a, b):
    """Multiplicities per individual target, from the two full D4 orbits."""
    return tuple(
        Counter(
            (r + x, s + y)
            for r, s in orbit(a)
            for x, y in orbit(b)
            if r + x >= s + y >= 0
        ).items()
    )


def product(P, Q, limit):
    """Activity coefficients scaled by d!, full unsymmetrized spatial labels."""
    result = {}
    for (d, r, s), c in P.items():
        for (e, a, b), h in Q.items():
            if d + e - (r + s + a + b) >= limit:
                continue
            k = d + e, r + a, s + b
            result[k] = result.get(k, 0) + comb(d + e, d) * c * h
    return {k: v for k, v in result.items() if v}


def corner_test(layers, m, L):
    """G=sum Tplus^(L-1-i) R^i; discard total tilted degree >= 2L."""
    Tplus, R = {}, {}
    for d in range(4 * L):
        for v, c in layers[d].items():
            for r, s in orbit(v):
                if d - r - s >= 2 * L:
                    continue
                assert d >= 2 * (abs(r) + abs(s)) - 1
                if min(r, s) >= 0:
                    Tplus[d, r, s] = c
                else:
                    R[d, r, s] = -c
    unit = {(0, 0, 0): 1}
    G = unit
    A = unit
    for _ in range(1, L):
        A = product(A, Tplus, 2 * L)
        G = product(G, R, 2 * L)
        for k, v in A.items():
            G[k] = G.get(k, 0) + v
    assert G[0, 0, 0] == 1
    out = {}
    for (i, a, b), v in G.items():
        u = key(m - a, m - b)
        if u[0] <= m and i > 0 and v:
            k = i, u
            out[k] = out.get(k, 0) + v
    return list(out.items())


def solve(m, D, cyl, report=False):
    """Generic exact ring computation. Input cyl[v][d]=d*p_d(v).
    Output layer d is d! times the recovered coefficient of p.
    For d >= first excluded order the values are diagnostic only.
    """
    L, first = orders(m)
    if D < 1:
        raise ValueError("positive degree required")
    Q = [(a, b) for a in range(1, m + 1) for b in range(a + 1)]
    M = (m, m)
    F = [{(0, 0): 1}]
    U = [{}]
    result = [0]
    G = []
    start = perf_counter()
    for d in range(1, D + 1):
        if d == 2 * m:
            G = corner_test(F, m, L)
        S = {}
        for i in range(1, d):
            scale = comb(d - 1, i - 1)
            for a, z in U[i].items():
                t = scale * z
                for b, w in F[d - i].items():
                    v = t * w
                    for c, h in spatial(a, b):
                        S[c] = S.get(c, 0) + h * v
        fac = factorial(d - 1)
        correction = sum(
            comb(d, i) * t * F[d - i].get(v, 0) for (i, v), t in G if i < d
        )
        value = fac * cyl[M][d] - S.get(M, 0) - correction
        if d < 2 * m:
            assert value == fac * cyl[M][d]
        # At d>=2m the terms with i=d have the spatial label M.
        # G has positive total displacement at most 2L-1+L-1 < 2m.
        assert all(i != d or v != (0, 0) for (i, v), t in G)
        result.append(value)
        ud = {v: value - fac * cyl[v][d] for v in Q}
        ud.update({v: -s for v, s in S.items() if v[0] > m and s})
        fd = {v: ud[v] + S.get(v, 0) for v in Q}
        fd[0, 0] = S.get((0, 0), 0)
        U.append({v: u for v, u in ud.items() if u})
        F.append({v: f for v, f in fd.items() if f})
        if report and d % 4 == 0:
            print(
                "degree",
                d,
                "layers",
                len(F[-1]),
                len(U[-1]),
                "elapsed",
                round(perf_counter() - start, 2),
                flush=True,
            )
    return result


def read_input(path, m, D, base):
    data = json.loads(Path(path).read_text("utf8"))
    if data["m"] < m or data["D"] < D:
        raise ValueError("insufficient cylinder data")
    # Only access periods inside the requested square, even for a larger input.
    return {
        (l, s): [horner(row, base) for row in data["coeff"][f"{l},{s}"][: D + 1]]
        for l in range(1, m + 1)
        for s in range(l + 1)
    }


def restore(values, base):
    out = [[0]]
    for j, z in enumerate(values[1:], 1):
        c, r = divmod(z, factorial(j - 1))
        if r:
            raise ArithmeticError("nonintegral planar marked coefficient")
        p = decode(c, base, 2 * j)
        if sum(p) != (-1) ** (j + 1) or p[0]:
            raise ArithmeticError(("invalid limiting value", j))
        out.append(p)
    return out


def symbolic(m, source, D=None, report=False):
    L, first = orders(m)
    D = first - 1 if D is None else D
    if not 1 <= D < first:
        raise ValueError("outside the proved range")
    B = polybase(D)
    cyl = read_input(source, m, D, B)
    return restore(solve(m, D, cyl, report), B)


def save(polys, m, path):
    L, first = orders(m)
    data = {
        "quantity": "j [X^j] (p - 2K - H)",
        "X": "exp(-2 abs(H))",
        "Y": "exp(-4 K)",
        "index": "rows[j][e] multiplies Y^e",
        "width": m,
        "L": L,
        "first_excluded": first,
        "rows": polys,
    }
    Path(path).write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", "utf8")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("output", type=Path)
    p.add_argument("--input", type=Path)
    p.add_argument("--D", type=int)
    args = p.parse_args()
    L, first = orders(args.m)
    D = args.D if args.D is not None else first - 1
    src = args.input
    if src is None:
        src = args.output.with_suffix(".strips.json")
        batch(args.m, D, src, True)
    polys = symbolic(args.m, src, D, True)
    save(polys, args.m, args.output)
    print("width", args.m, "order", D, "L", L, "saved", args.output)
