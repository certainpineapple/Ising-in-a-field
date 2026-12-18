"""Pressure reconstruction from the family of algebraic layers."""

from argparse import ArgumentParser
from math import factorial
from multiprocessing import Pool
from pathlib import Path
from time import perf_counter
import json

from corner_poles import base_series, evaluate, input_polys, limit, recover
from pole_table import interpolate

ROOT = Path(__file__).resolve().parents[1] / "data"
P = 2**521 - 1


def extra(tab, J, N, y, p):
    vals = []
    for j in range(1, J + 1):
        out = {}
        for d in range(1, (N + 1 - j) // 2 + 1):
            if d > tab["D"]:
                raise ValueError("short layer table")
            pref = (
                pow(y, 2 * d - j - 2, p)
                * pow(1 - y, 2 * d - 1, p)
                * pow(factorial(2 * d - 1 + j), -1, p)
                % p
            )
            for h in range(d // 2 + 1):
                out[d - h, h] = (
                    pref
                    * evaluate(tab["layers"][j].get(f"{d},{d - 2 * h}", []), y, p)
                    % p
                )
        vals.append(out)
    return tuple(vals)


def direct(tab, m, source):
    """Independent square checks. The only imposed conditions are support and symmetry."""
    N = 2 * m + 1
    group = input_polys(source, m, N)
    counts = [0] * (tab["J"] + 1)
    p = tab["modulus"]
    for y in tab["Y"]:
        cyl = {v: [evaluate(t, y, p) for t in terms] for v, terms in group.items()}
        _, phi, err = base_series(m, N, cyl, y, p, False)
        if any(err.values()):
            raise ArithmeticError("square")
        for j, col in enumerate(extra(tab, tab["J"], N, y, p), 1):
            for v, c in col.items():
                d = sum(v)
                if v[0] > m:
                    continue
                if c != phi[2 * d - 1 + j].get(v, 0):
                    raise ArithmeticError((y, v, j))
                if d > j + 1:
                    counts[j] += 1
    return counts


def sample(a):
    m, J, N, polys, extra_j, y, p = a
    val, stat = recover(m, N, polys, y, p, extra=extra_j)
    if None in val:
        raise ArithmeticError(("insufficient", y, val.index(None)))
    return val, stat


def table(m, source, tab, workers=1, p=P):
    J = tab["J"]
    N = limit(m) + J
    if N > 4 * m - 2 + J + 1 or 2 ** (6 * N + 4) >= p:
        raise ValueError("parameters")
    polys = input_polys(source, m, N)
    jobs = [(m, J, N, polys, extra(tab, J, N, y, p), y, p) for y in range(2, 2 * N + 3)]
    if workers > 1:
        with Pool(workers) as pool:
            out = pool.map(sample, jobs)
    else:
        out = list(map(sample, jobs))
    rows = [[0]]
    for j in range(1, N + 1):
        v = interpolate([a[j] for a, _ in out], 2 * j, p)
        if v[0] or sum(v) != (-1) ** (j + 1) or max(map(abs, v)) >= 1 << (6 * j + 3):
            raise ArithmeticError(("invalid row", j))
        rows.append(v)
    return dict(
        quantity="j [X^j] (p - 2K - abs(H))",
        X="exp(-2 abs(H))",
        Y="exp(-4 K)",
        index="rows[j][e] multiplies Y^e",
        width=m,
        leading_layers=J + 1,
        first_excluded=N + 1,
        samples=len(out),
        modulus=p,
        source_system_sizes=sorted({s for _, s in out}),
        rows=rows,
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("source", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--check", type=Path)
    p.add_argument("--direct", action="store_true")
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--layers", type=int, choices=range(1, 6))
    a = p.parse_args()
    t = perf_counter()
    tab = json.loads((ROOT / "family32.json").read_text("utf8"))
    if a.layers:
        tab["J"] = a.layers - 1
    if a.direct:
        print("checks excluding matches", direct(tab, a.m, a.source), flush=True)
    if a.out:
        ans = table(a.m, a.source, tab, a.workers)
        a.out.write_text(json.dumps(ans, indent=1) + "\n", encoding="utf8")
        print(
            "systems",
            ans["source_system_sizes"],
            "time",
            round(perf_counter() - t, 2),
            flush=True,
        )
        if a.check:
            ref = json.loads(a.check.read_text("utf8"))["rows"]
            if ans["rows"] != ref[: len(ans["rows"])]:
                raise ArithmeticError("pressure mismatch")
            print(
                "agreement through",
                len(ans["rows"]) - 1,
                "including",
                sum(map(len, ans["rows"][1:])),
                "positions",
            )
