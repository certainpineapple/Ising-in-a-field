"""A 36-order certificate for q<=1/4, using Parseval shell bounds.
--fresh regenerates all coefficients and the search parameters in memory.
"""

from fractions import Fraction as F
from math import isqrt, comb
from pathlib import Path
import json
from contour_tail import area_counts, CUTOFF, KIND, coarse, finite, search
from chain_density import low_bound
from pressure_inverse import series_table


def square_bound(r, n):
    x = r ** (-2)
    M = [1 / (1 - x)]
    for i in range(1, 7):
        M.append((n**i + x * sum(comb(i, j) * v for j, v in enumerate(M))) / (1 - x))
    return [
        F(1 + isqrt((M[2 * k].numerator << 320) // M[2 * k].denominator), 1 << 160)
        / r**n
        for k in KIND
    ]


def verify(fresh=False, report=False):
    q, T = F(1, 4), F(21, 20)
    c = area_counts(CUTOFF)
    if fresh:
        from strip_shanks import build, combine

        a = combine(17, build(17, 36, None, report), 36)
        radii = search(c, q, T, 47)
    else:
        a = series_table()[:37]
        rows = json.loads(
            (
                Path(__file__).resolve().parents[1] / "data" / "contour_tail.json"
            ).read_text("utf8")
        )
        radii = next(v["radii"] for v in rows if F(v["q"]) == q)
    b = low_bound(36, table=a)
    d = finite(c, q, T, radii, 37, square_bound)[3] / q**4
    e = coarse(q, F(26, 25), F(73, 100), square=True)[3] / q**4
    if b <= F("0.29255") or d >= F("0.14884") or e >= F("0.003136"):
        raise ArithmeticError("slope")
    if report:
        print(
            "36 orders:",
            float(b),
            "minus",
            float(d),
            float(e),
            "remains",
            float(b - d - e),
        )
    return a, b, d, e


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--fresh", action="store_true")
    a = p.parse_args()
    verify(a.fresh, True)
