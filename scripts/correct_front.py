"""One extra exact order from the leading homogeneous part of the cylinder determinant."""

from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import json
from argparse import ArgumentParser
from box_pressure import orders, solve, read_input, restore
from box_strips import polybase, batch
from pair_front import front


def defects(m, Y):
    """Return the two terms of [X^D Z^(m,m)] G F(p), before scaling by D!."""
    L, D = orders(m)
    bulk = side = F(0)
    if D == 3 * m + 2 * L:
        alpha = Y * (1 - Y)
        side = (
            2
            * front(m + 1, 0, Y)
            * alpha ** (m + 2 * L - 1)
            * comb(m + 2 * L - 1, L - 1)
        )
    if D == 4 * m - L:
        limit = 3 * L - 2
        rows = {
            (i, d - i): front(i, d - i, Y)
            for d in range(1, limit + 1)
            for i in range(d + 1)
        }
        p = {(0, 0): 1}
        for step in range(L - 1):
            q = {}
            for (r, s), a in p.items():
                for (i, j), b in rows.items():
                    if r + s + i + j <= limit:
                        v = r + i, s + j
                        q[v] = q.get(v, 0) + a * b
            p = q
        bulk = sum((a * front(m - i, m - j, Y) for (i, j), a in p.items()), F(0))
    return bulk, side


def symbolic(m, source, verbose=False):
    L, D = orders(m)
    B = polybase(D)
    cyl = read_input(source, m, D, B)
    seq = solve(m, D, cyl, verbose)
    correction = factorial(D) * sum(defects(m, B))
    if correction.denominator != 1:
        raise ArithmeticError("D! correction not integral")
    seq[D] += correction.numerator
    return restore(seq, B)


def save(polys, m, path):
    L, D = orders(m)
    assert len(polys) == D + 1
    data = {
        "quantity": "j [X^j] (p - 2K - abs(H))",
        "X": "exp(-2 abs(H))",
        "Y": "exp(-4 K)",
        "index": "rows[j][e] multiplies Y^e",
        "width": m,
        "L": L,
        "front_correction": D,
        "first_excluded": D + 1,
        "rows": polys,
    }
    Path(path).write_bytes(
        (json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode("utf8")
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("out", type=Path)
    p.add_argument("--input", type=Path)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    L, D = orders(args.m)
    src = args.input or args.out.with_suffix(".strips.json")
    if not args.input:
        batch(args.m, D, src, True)
    polys = symbolic(args.m, src, True)
    if args.compare:
        data = json.loads(args.compare.read_text("utf8"))["rows"]
        j = min(len(data), len(polys))
        if data[:j] != polys[:j]:
            raise ArithmeticError([i for i in range(j) if data[i] != polys[i]])
        print("overlap through", j - 1, flush=True)
    save(polys, args.m, args.out)
    print("width", args.m, "corrected through", D, "saved", args.out)
