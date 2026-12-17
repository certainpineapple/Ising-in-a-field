"""Integer coefficient and rational support checks for the field derivative in the variable tanh(h)."""

from fractions import Fraction as F
from math import comb
from pressure_inverse import series_table, scaled, times, add
from walk_gap import read_cert, certificate
from pathlib import Path
import json

WITNESS = Path(__file__).resolve().parents[1] / "data" / "response_gap.json"


def positive_rows(table=None):
    # P_m(v) = (1+v)^(2m) v^(1-m) sum_j j² binom(2m,m+j) a_j.
    a = scaled(series_table() if table is None else table)
    rows = []
    for m in range(1, len(a)):
        p = []
        for j in range(1, m + 1):
            w = 2 * (m - j)
            term = times(a[j], [comb(w, k) for k in range(w + 1)])
            p = add(p, term, j * j * comb(2 * m, m + j))
        if any(p[: m - 1]) or any(p[2 * m - 1 :]):
            raise ArithmeticError(("degree", m))
        row = p[m - 1 : 2 * m - 1]
        if len(row) != m or min(row) <= 0 or row[-1] != comb(2 * m, m + 1):
            raise ArithmeticError(("sign or leading term", m))
        rows.append(row)
    return rows


def search():
    q = F(29, 50)
    _, w = certificate((1 - q) / (1 + q), memory=9, steps=280)
    unit = 1 << 40
    return dict(
        unit=unit, rows=[dict(q=str(q), memory=9, w=[int(z * unit) for z in w])]
    )


def certify(obj=None):
    rows = positive_rows()
    if len(rows) != 46:
        raise ArithmeticError("unexpected input order")
    # The search uses floats. The returned lower bound is verified over Q.
    if obj is None:
        obj = json.loads(WITNESS.read_text(encoding="utf8"))
    if len(obj["rows"]) != 1 or obj["rows"][0]["memory"] != 9:
        raise ArithmeticError("memory")
    gap = 1 - read_cert(obj)[F(29, 50)]
    if not gap > F(10935, 10**6) > F(1, 2 * (len(rows) + 1)):
        raise ArithmeticError("insufficient support gap")
    return rows, gap


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--search", action="store_true")
    args = p.parse_args()
    if args.search:
        obj = search()
        rows, gap = certify(obj)
        WITNESS.write_text(
            json.dumps(obj, indent=1) + "\n", encoding="utf8", newline="\n"
        )
    else:
        rows, gap = certify()
    print("orders", len(rows), "strictly positive coefficients", sum(map(len, rows)))
    print("support gap > 10935/1000000 > 1/94, approximate lower bound", float(gap))
