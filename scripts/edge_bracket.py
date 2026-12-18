"""Finite checks of diagonal Hankel pressure and magnetization signs.
Each input cylinder and the independent plane use their own Lee-Yang tails.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

from intervals import I
from strip_arithmetic import Jet, minors
from field_series import enclose
from box_strips import cylinder

from period_inputs import ROOT


def estimate(l, Y, X, source=None, N=35):
    if l < 1 or not 0 < X < 1 or not 0 < Y < 1:
        raise ValueError("parameters")
    m = (5 * l + 2) // 3 + 5
    L = l + 4
    q = (2 * m + 1 - L) * L
    group = None
    if source:
        a = json.loads(Path(source).read_text("utf8"))
        if m > a["m"] or N > a["D"]:
            raise ValueError("missing raw data")
        group = a["coeff"]
    vals = {}

    def one(i, j):
        i, j = sorted((abs(i), abs(j)), reverse=True)
        if (i, j) in vals:
            return vals[i, j]
        tab = group[f"{i},{j}"] if group is not None else cylinder(i, j, N)
        v = w = F(0)
        for b in range(1, N + 1):
            c = F(0)
            for t in tab[b][::-1]:
                c = c * Y + t
            if abs(c) > 1:
                raise ArithmeticError("Lee-Yang coefficient")
            c *= X**b
            v += c / b
            w -= 2 * c
        tail = X ** (N + 1) / (1 - X)
        vals[i, j] = Jet(
            I(v - tail / (N + 1), v + tail / (N + 1)), I(w - 2 * tail, w + 2 * tail)
        )
        return vals[i, j]

    out = []
    for j in range(l, L + 1):
        v = one(m, m) * (q - j * (2 * m + 1 - j))
        for h in range(j - m, m + 1):
            v = v + one(j - h, h) * j
        out.append(v / q)
    return [out[0] + a / b for a, b in minors(out)]


def compare(l, Y, X, source=None, N=35):
    vals = estimate(l, Y, X, source, N)
    ref = enclose(Y, X, table=ROOT / "pressure46.json")
    P = I(*ref["P"])
    m = I(*ref["M"])
    return [(b.p - P, b.h + 1 - m) for b in vals]


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("l", type=int)
    ap.add_argument("Y", type=F)
    ap.add_argument("X", type=F)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--order", type=int, default=35)
    ap.add_argument("--places", type=int, default=40)
    a = ap.parse_args()
    for b, (u, v) in enumerate(compare(a.l, a.Y, a.X, a.source, a.order), 2):
        print(b, "pressure minus plane", u.text(a.places))
        print(b, "magnetization minus plane", v.text(a.places))
