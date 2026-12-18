"""Recover exact thermal and angular polynomials for a family of fixed layers.
Generation uses the local Schur paths and the short square only.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, lcm
from multiprocessing import Pool
from pathlib import Path
from time import perf_counter
import json

from layer_algebra import newton
from layer_algebra import sym, choose, power_s
from pole_table import interpolate
from layer_engine import prepare, solve, saturation, PRIME

ROOT = Path(__file__).resolve().parents[1] / "data"


def magnitude(j, d):
    n = 2 * d + j - 1
    if n < 0:
        return 0
    return (
        factorial(n)
        * (1 << (8 * n + 12))
        * (comb(2 * d + 3 * j, 3 * j + 1) if d > 0 else 2 ** (1 - 2 * d))
    )


def samples(args):
    J, D, y, p = args
    t = perf_counter()
    data = prepare(J, y, p)
    cnt = saturation(data[0], J, y, p)
    angles = list(range(2, (D + 2 * (J // 4)) // 2 + 5))
    values = [solve(J, D, y, u, data, p) for u in angles]
    s = [(u + pow(u, -1, p)) % p for u in angles]
    xx = [v * v % p for v in s]
    rows = {}
    for j in range(J + 1):
        m = j // 4
        for d in range(-m, D + 1):
            n = 2 * d + j - 1
            if n < 0:
                continue
            k = (d + 2 * m) // 2
            a = newton(
                xx, [z[j][d] * pow(v, -(d % 2), p) % p for z, v in zip(values, s)], k, p
            )
            factor = (
                factorial(n) * pow(y, j + 2 - 2 * d, p) * pow(1 - y, 1 - 2 * d, p) % p
            )
            for i in range(k + 1):
                e = 2 * i + d % 2
                rows[j, d, e] = (
                    factor
                    * sum(a[b] * comb(2 * b + d % 2, b - i) for b in range(i, k + 1))
                    % p
                )
    print(
        "Y",
        y,
        "seconds",
        round(perf_counter() - t, 2),
        "angles",
        len(s),
        "saturated",
        cnt,
        flush=True,
    )
    return rows


def generate(J, D, p=PRIME, workers=1):
    if D < 7 * J + 2 or J < 1:
        raise ValueError("insufficient length")
    if any(
        2 * magnitude(j, d) >= p for j in range(J + 1) for d in range(-(j // 4), D + 1)
    ):
        raise ValueError("insufficient precision")
    ys = list(range(2, 3 * J + 5))
    jobs = [(J, D, y, p) for y in ys]
    if workers > 1:
        with Pool(workers) as pool:
            values = pool.map(samples, jobs, chunksize=1)
    else:
        values = list(map(samples, jobs))
    rows = [{} for _ in range(J + 1)]
    for k in values[0]:
        j, d, e = k
        r = interpolate([a[k] for a in values], 3 * j + 1, p)
        if max(map(abs, r)) > magnitude(j, d):
            raise ArithmeticError(("lift", k))
        if any(r):
            rows[j][f"{d},{e}"] = r
    return dict(
        quantity="(2d-1+j)! Y^(j+2-2d) (1-Y)^(1-2d) [t^d eta^e] F_j",
        index="layers[j][d,e][power of Y], e>=0, omitted values zero",
        J=J,
        D=D,
        modulus=p,
        Y=ys,
        eta=list(range(2, (D + 2 * (J // 4)) // 2 + 5)),
        layers=rows,
    )


@lru_cache(None)
def basis(j, r, d):
    u = defaultdict(F)
    for i in range(r // 2 + 1):
        v = (-1) ** i * choose(F(4 * j + 1, 2), i)
        for e, c in power_s(F(2 * j + 1, 2) - d, r - 2 * i).items():
            u[e] += c * v
    return dict(u)


def numerator(table, j, D=None):
    m = j // 4
    if D is None:
        D = 7 * j + 2
    if D < 7 * j + 2 or table["D"] < D:
        raise ValueError("insufficient length")
    poly = defaultdict(lambda: defaultdict(F))
    for k, row in table["layers"][j].items():
        d, e = map(int, k.split(","))
        if d > D:
            continue
        for h, b in enumerate(row):
            if b:
                for i, c in sym(e).items():
                    poly[d][i, h] += c * F(b, factorial(2 * d - 1 + j))
    ret = defaultdict(F)
    for r in range(D + m + 1):
        for d in range(-m, r - m + 1):
            f = basis(j, r - m - d, d)
            for (e, h), c in poly[d].items():
                if c:
                    for k, b in f.items():
                        ret[r, e + k, h] += b * c
    ret = {k: v for k, v in ret.items() if v}
    den = lcm(*(v.denominator for v in ret.values()))
    rows = [{} for _ in range(max(k[0] for k in ret) + 1)]
    for (r, e, h), v in sorted(ret.items()):
        if e > r + m or (r - m - e) % 2 or h > 3 * j + 1:
            raise ArithmeticError(("support", j, r, e, h))
        rows[r].setdefault(str(e), [0] * (3 * j + 2))[h] = int(v * den)
    return dict(j=j, denominator=den, rows=rows)


def verify(table):
    out = []
    for j in range(table["J"] + 1):
        a = numerator(table, j)
        if a != numerator(table, j, table["D"]):
            raise ArithmeticError(("tail", j))
        rows = a["rows"]
        print(
            "layer",
            j,
            "z",
            len(rows) - 1,
            "s",
            max(int(k) for row in rows for k in row),
            "den",
            a["denominator"],
            "terms",
            sum(bool(c) for row in rows for b in row.values() for c in b),
            flush=True,
        )
        out.append(a)
    return dict(
        quantity="P_j multiplied by its denominator",
        index="layers[j].rows[degree z][degree s][degree Y]",
        layers=out,
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("J", type=int)
    a.add_argument("table", type=Path)
    a.add_argument("out", type=Path)
    a.add_argument("--workers", type=int, default=1)
    a.add_argument("--extra", type=int, default=2)
    a.add_argument("--reuse", action="store_true")
    args = a.parse_args()
    if args.reuse:
        t = json.loads(args.table.read_text("utf8"))
        if t["J"] != args.J:
            raise ValueError("incorrect grade")
    else:
        t = generate(args.J, 7 * args.J + 2 + args.extra, workers=args.workers)
        args.table.write_text(json.dumps(t, indent=1) + "\n", encoding="utf8")
    out = verify(t)
    args.out.write_text(json.dumps(out, indent=1) + "\n", encoding="utf8")
