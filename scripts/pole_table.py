"""Interpolate the full temperature polynomials from the normalized boundary system.
No plane data or wider cylinders are loaded as input. Python standard library.
"""

from argparse import ArgumentParser
from pathlib import Path
from time import perf_counter
import json
from corner_poles import limit, input_polys, recover


def interpolate(samples, degree, p, first=2):
    """Ascending coefficients from consecutive abscissae. Check all extra samples."""
    if len(samples) < degree + 1:
        raise ValueError("too few points")
    row = list(samples)
    v = [0] * (degree + 1)
    g = [1]
    for i in range(degree + 1):
        for j, c in enumerate(g):
            v[j] = (v[j] + row[0] * c) % p
        row = [(y - x) % p for x, y in zip(row, row[1:])]
        inv = pow(i + 1, -1, p)
        g = [((b - (first + i) * a) * inv) % p for a, b in zip(g + [0], [0] + g)]
    if any(row):
        raise ArithmeticError("sample degree mismatch")
    return [a if a <= p // 2 else a - p for a in v]


def one(args):
    m, N, series, y, p, leading = args
    a, stats = recover(m, N, series, y, p, leading)
    if None in a:
        raise ArithmeticError(("insufficient constraints", y, a.index(None)))
    return a, stats


def table(m, source, N=None, leading=True, workers=1, verbose=False):
    N = limit(m, leading) if N is None else N
    if not 2 * m <= N <= limit(m, leading):
        raise ValueError("outside proved range")
    p = 2**521 - 1
    if 6 * N + 4 >= 521:
        raise ValueError("larger modulus required")
    polys = input_polys(source, m, N)
    tasks = [(m, N, polys, y, p, leading) for y in range(2, 2 * N + 3)]
    pool = None
    if workers > 1:
        from concurrent.futures import ProcessPoolExecutor

        pool = ProcessPoolExecutor(max_workers=workers)
    start = perf_counter()
    solutions = []
    ranks = set()
    try:
        for a, stats in pool.map(one, tasks) if pool else map(one, tasks):
            solutions.append(a)
            ranks.add(stats)
            if verbose and (
                len(solutions) % 10 == 0 or len(solutions) in (1, len(tasks))
            ):
                print(
                    "samples",
                    len(solutions),
                    len(tasks),
                    "elapsed",
                    round(perf_counter() - start, 2),
                    flush=True,
                )
    finally:
        if pool:
            pool.shutdown()
    rows = [[0]]
    for j in range(1, N + 1):
        c = interpolate([a[j] for a in solutions], 2 * j, p)
        if c[0] or sum(c) != (-1) ** (j + 1) or max(map(abs, c)) >= 1 << (6 * j + 3):
            raise ArithmeticError(("invalid polynomial", j))
        rows.append(c)
    return dict(
        quantity="j [X^j] (p - 2K - abs(H))",
        X="exp(-2 abs(H))",
        Y="exp(-4 K)",
        index="rows[j][e] multiplies Y^e",
        width=m,
        leading=leading,
        first_excluded=N + 1,
        samples=len(tasks),
        modulus=p,
        source_system_sizes=sorted(ranks),
        rows=rows,
    )


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("m", type=int)
    ap.add_argument("source", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--order", type=int)
    ap.add_argument("--without-leading", action="store_true")
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--check", type=Path)
    a = ap.parse_args()
    t = table(a.m, a.source, a.order, not a.without_leading, a.workers, True)
    a.out.write_text(json.dumps(t, indent=1) + "\n", encoding="utf8")
    print("written", a.out, "system sizes", t["source_system_sizes"], flush=True)
    if a.check:
        known = json.loads(a.check.read_text("utf8"))["rows"]
        diff = [j for j, row in enumerate(t["rows"]) if known[j] != row]
        if diff:
            raise ArithmeticError(("reference mismatch", diff))
        print(
            "full polynomial equality through",
            len(t["rows"]) - 1,
            "including",
            sum(len(row) for row in t["rows"][1:]),
            "positions",
        )
