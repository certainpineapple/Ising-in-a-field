"""Recover the second layer, and optionally the entire square pressure polynomial.
No comparison file is opened before both outputs have been written.
"""

from argparse import ArgumentParser
from math import factorial, comb
from multiprocessing import Pool
from pathlib import Path
from time import perf_counter
import json

from corner_poles import limit, input_polys, recover, evaluate, reduce_fraction
from pair_front import front
from pole_table import interpolate
from second_layer import P, two_layers


def bound(d):
    j = 2 * d
    return factorial(j) * (1 << (8 * j + 12)) * comb(j + 4, 4)


def generate(D, n=85, p=P, samples=6, workers=1):
    if D < 1 or samples < 5 or bound(D) * 2 >= p:
        raise ValueError("invalid D, samples or modulus")
    grid = list(range(2, 2 + samples))
    args = [(D, y, n, p) for y in grid]
    if workers > 1:
        with Pool(workers) as pool:
            raw = pool.starmap(two_layers, args)
    else:
        raw = [two_layers(*a) for a in args]
    data = {}
    for i, j in sorted(raw[0], key=lambda k: (sum(k), k[1])):
        if i < j:
            continue
        d = i + j
        F = factorial(2 * d)
        col = []
        for y, S in zip(grid, raw):
            a, b = S[i, j]
            if a != reduce_fraction(front(i, j, y), p):
                raise ArithmeticError(("leading layer", i, j, y))
            den = y ** max(0, 2 * d - 3) * (1 - y) ** (2 * d - 1)
            col.append(b * F * pow(den, -1, p) % p)
        row = interpolate(col, 4, p)
        if max(abs(x) for x in row) > bound(d):
            raise ArithmeticError("residue lift")
        data[f"{i},{j}"] = row
    return dict(
        quantity="(2d)! [X^(2d) Z^i W^j] Phi / (Y^max(0,2d-3) (1-Y)^(2d-1))",
        variables="d=i+j>0, i>=j>=0, rows ascending in Y",
        max_length=D,
        auxiliary_period=n,
        max_negative_per_row=3,
        samples=grid,
        modulus=p,
        rows=data,
    )


def layer(data, y, p):
    result = {}
    for key, row in data["rows"].items():
        i, j = map(int, key.split(","))
        d = i + j
        z = evaluate(row, y, p) * pow(factorial(2 * d), -1, p) % p
        result[i, j] = z * pow(y, max(0, 2 * d - 3), p) * pow(1 - y, 2 * d - 1, p) % p
    return result


def sample(args):
    m, N, polys, data, y, p = args
    vals, stats = recover(m, N, polys, y, p, extra=(layer(data, y, p),))
    if None in vals:
        raise ArithmeticError(("insufficient constraints", y, vals.index(None)))
    return vals, stats


def table(m, source, data, workers=1, p=P):
    N = limit(m) + 1
    if N // 2 > data["max_length"] or 2 ** (6 * N + 4) >= p:
        raise ValueError("insufficient precision")
    polys = input_polys(source, m, N)
    args = [(m, N, polys, data, y, p) for y in range(2, 2 * N + 3)]
    if workers > 1:
        with Pool(workers) as pool:
            out = pool.map(sample, args)
    else:
        out = [sample(x) for x in args]
    rows = [[0]]
    for j in range(1, N + 1):
        r = interpolate([a[j] for a, _ in out], 2 * j, p)
        if r[0] or sum(r) != (-1) ** (j + 1) or max(map(abs, r)) >= 1 << (6 * j + 3):
            raise ArithmeticError(("invalid polynomial", j))
        rows.append(r)
    return dict(
        quantity="j [X^j] (p - 2K - abs(H))",
        X="exp(-2 abs(H))",
        Y="exp(-4 K)",
        index="rows[j][e] multiplies Y^e",
        width=m,
        leading_layers=2,
        first_excluded=N + 1,
        samples=len(out),
        modulus=p,
        source_system_sizes=sorted({s for _, s in out}),
        rows=rows,
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("m", type=int)
    ap.add_argument("source", type=Path)
    ap.add_argument("layers", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--n", type=int, default=85)
    ap.add_argument("--check", type=Path)
    a = ap.parse_args()
    t = perf_counter()
    raw = generate((limit(a.m) + 1) // 2, n=a.n, workers=a.workers)
    a.layers.write_text(json.dumps(raw, indent=1) + "\n", encoding="utf8")
    print(
        "layers",
        a.layers,
        len(raw["rows"]),
        "elapsed",
        round(perf_counter() - t, 2),
        flush=True,
    )
    ans = table(a.m, a.source, raw, workers=a.workers)
    a.out.write_text(json.dumps(ans, indent=1) + "\n", encoding="utf8")
    print(
        "written",
        a.out,
        "system sizes",
        ans["source_system_sizes"],
        "elapsed",
        round(perf_counter() - t, 2),
        flush=True,
    )
    if a.check:
        ref = json.loads(a.check.read_text("utf8"))["rows"]
        diff = [i for i, row in enumerate(ans["rows"]) if row != ref[i]]
        if diff:
            raise ArithmeticError(("reference mismatch", diff))
        print(
            "agreement through",
            len(ans["rows"]) - 1,
            "including",
            sum(len(row) for row in ans["rows"][1:]),
            "positions",
        )
