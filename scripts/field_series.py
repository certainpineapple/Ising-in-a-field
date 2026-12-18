"""Rational pressure and magnetization intervals from the two-variable series.
Y = exp(-4 K), X = exp(-2 |H|). Use --negative for H < 0.
Input fractions and terminating decimals are interpreted exactly.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json
from intervals import ln_bounds, decimal

DEFAULT = Path(__file__).resolve().parents[1] / "data/pressure46.json"


def enclose(Y, X, d=None, negative=False, bits=160, table=DEFAULT):
    if not all(isinstance(t, F) and 0 < t < 1 for t in (X, Y)):
        raise ValueError("require rational X,Y strictly between zero and one")
    a = json.loads(Path(table).read_text("utf8"))
    rows = a["rows"]
    if d is None:
        d = len(rows) - 1
    if type(d) != int or not 1 <= d < len(rows) or d >= a["first_excluded"]:
        raise ValueError("degree outside the table or the verified range")
    if type(bits) != int or bits < 16:
        raise ValueError("need at least 16 bits")
    c = F(0)
    m = F(1)
    for j, row in enumerate(rows[1 : d + 1], 1):
        if len(row) != 2 * j + 1 or not all(type(t) == int for t in row):
            raise ValueError("invalid coefficient row")
        b = F(0)
        for t in reversed(row):
            b = b * Y + t
        if abs(b) > 1:
            raise ArithmeticError("inconsistent coefficient")
        term = b * X**j
        c += term / j
        m -= 2 * term
    g, h = ln_bounds(1 / (Y * X), bits + 4)
    tail = X ** (d + 1) / (1 - X)
    ep = tail / (d + 1)
    lo = max(0, m - 2 * tail)
    hi = min(1, m + 2 * tail)
    if lo > hi:
        raise ArithmeticError("empty interval")
    return {
        "degree": d,
        "p": (g / 2 + c - ep, h / 2 + c + ep),
        "P": (c - ep, c + ep),
        "M": (-hi, -lo) if negative else (lo, hi),
        "ep": ep,
        "em": 2 * tail,
    }


if __name__ == "__main__":
    s = ArgumentParser(description=__doc__)
    s.add_argument("Y", type=F)
    s.add_argument("X", type=F)
    s.add_argument("--negative", action="store_true")
    s.add_argument("--degree", type=int)
    s.add_argument("--places", type=int, default=23)
    s.add_argument("--table", type=Path, default=DEFAULT)
    a = s.parse_args()
    if a.places < 1:
        s.error("use positive decimal places")
    b = enclose(a.Y, a.X, a.degree, a.negative, max(160, a.places * 4 + 16), a.table)
    print("degree", b["degree"])
    for label in ("p", "P", "M"):
        l, r = b[label]
        print(
            label,
            "[",
            decimal(l, a.places, False),
            ",",
            decimal(r, a.places, True),
            "]",
        )
    print("absolute truncation bounds for p, M", b["ep"], b["em"])
