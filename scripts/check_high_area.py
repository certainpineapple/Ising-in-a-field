"""Recompute the two high-area bands and the nested-end pole multipliers."""

from argparse import ArgumentParser
from math import isqrt
from fractions import Fraction as Q
from pathlib import Path
import json
from rod_band import nested_value, subleading, isotropic, coefficient, closed
from rod_shapes import count
from rod_pressure import check, check_rectangles, expanded, total
from pressure_inverse import load_table

OUT = Path(__file__).resolve().parents[1] / "output/checks/high_area.json"


def verify():
    poles = []
    for b in range(1, 13):
        for r in (Q(2), Q(3, 7), Q(-3, 2)):
            p = nested_value(b, r)
            if p != subleading(b, r):
                raise ArithmeticError("pole")
            poles.append([b, str(r), str(p)])
    inverse = []
    for a in range(2, 10):
        for b in range(2, a + 1):
            for L in range(a + b - 2):
                d = (a - 1) * (b - 1) - L
                v = count(a, b, d)
                if not v == coefficient(a, b, d) == closed(a, b, d) > 0:
                    raise ArithmeticError((a, b, d, v))
                inverse.append([a, b, d, v])
    outer = []
    for n, row in enumerate(load_table()[3:], 3):
        for m in range(1 + isqrt(4 * (n - 1) - 1), 3 + isqrt(4 * (n - 2) - 1)):
            z = isotropic(n, n - m)
            if z != row[n - m]:
                raise ArithmeticError(("top", n, m))
            outer.append([n, n - m, z])
    big = [isotropic(10000, d) for d in (9800, 9799)]
    if big != [5, 416675247712683556]:
        raise ArithmeticError("ten thousand")
    checks = check(12)
    rect = check_rectangles(11)
    if (len(inverse), len(outer), checks, rect) != (324, 76, (792, 274, 90), (55, 15)):
        raise ArithmeticError("counts")
    diagonal = {}
    for m in range(3, 25):
        vals = []
        for k in range(1 if m == 3 else m - 1):
            v = expanded(m, k)
            if v != total(m, k):
                raise ArithmeticError((m, k))
            vals.append(str(v))
        diagonal[m] = vals
    if diagonal[10] != ["1", "6", "22", "68", "187", "426", "914", "1728", "2978"]:
        raise ArithmeticError("diagonal")
    return dict(
        pole_b_r_value=poles,
        inverse_a_b_d_count=inverse,
        top_n_d_value=outer,
        inverse_10000=big,
        pressure_shape_diagonal_saved=checks,
        rectangle_all_boundary=rect,
        pressure_descending=diagonal,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    s = json.dumps(verify(), indent=2) + "\n"
    if args.write:
        OUT.write_text(s, encoding="utf8", newline="\n")
    if OUT.read_text(encoding="utf8") != s:
        raise ArithmeticError("report")
    print(
        "36 nested pole values, 324 inverse shapes, 76 inverse table entries, 792 pressure shapes, 274 diagonal, 90 pressure table and 55 rectangle comparisons (15 on boundary)"
    )


if __name__ == "__main__":
    main()
