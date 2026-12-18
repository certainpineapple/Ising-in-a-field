"""Recompute the directional table, two-way sweep and four exact rational functions."""

from pathlib import Path
from argparse import ArgumentParser
import json
from math import isqrt
from sympy import QQ, __version__
from sympy.polys.fields import field
from directional_inverse import generate, direct
from directional_sweep import coefficients
from pressure_inverse import load_table
from rod_spectrum import solve

FILE = Path(__file__).resolve().parents[1] / "output/checks/directional.json"


def rational():
    K, s, r = field("s,r", QQ)
    result = solve(4, s, r)
    B4 = [
        [1, 7, 12, 5, 0, 0, 0, 0, 0],
        [0, 5, 5, -4, -6, 0, 0, 0, 0],
        [0, 1, -4, -23, -21, -3, 0, 0, 0],
        [0, 0, -7, -22, -7, 8, 3, 0, 0],
        [0, 0, -3, -8, 7, 22, 7, 0, 0],
        [0, 0, 0, 3, 21, 23, 4, -1, 0],
        [0, 0, 0, 0, 6, 4, -5, -5, 0],
        [0, 0, 0, 0, 0, -5, -12, -7, -1],
    ]
    numerator = s * sum(
        c * r**i * s**j for i, row in enumerate(B4) for j, c in enumerate(row)
    )
    denom = (
        (1 - s) ** 7
        * (1 + s)
        * (1 - r * s) ** 3
        * (1 - r * r * s) ** 2
        * (1 - r**3 * s)
    )
    functions = [
        1 + r,
        1 / (1 - s),
        s / ((1 - s) ** 3 * (1 - r * s)),
        s
        * (1 + 2 * s + 2 * r * s + r * s * s)
        / ((1 - s) ** 5 * (1 - r * s) * (1 - r * r * s)),
        numerator / denom,
    ]
    if result != functions:
        raise ArithmeticError("symbolic functions")
    if not numerator.to_poly().gcd(denom.to_poly()).is_ground:
        raise ArithmeticError("not reduced")
    return B4


def table(n):
    saved = load_table()
    rows = generate(n)
    if rows[1] != {(0, 1): 1, (1, 0): 1, (1, 1): 1}:
        raise ArithmeticError("first")
    data = []
    for j, row in enumerate(rows[2:], 2):
        diag = [0] * len(saved[j])
        for (i, k), c in sorted(row.items()):
            a, b, d = j - k, j - i, i + k - j
            if a < 1 or b < 1 or not 0 <= d <= (a - 1) * (b - 1) or row[k, i] != c:
                raise ArithmeticError((i, k, j))
            data.append([a, b, d, c])
            diag[d] += c
        if diag != saved[j]:
            raise ArithmeticError("diagonal")
    return data


def sweep():
    runs = []
    for n, u, v, p in [(5, 2, 9, 0), (8, 1, 4, 65537), (23, 3, 7, 1000003)]:
        if p and any(p % k == 0 for k in range(2, isqrt(p) + 1)):
            raise ArithmeticError("composite")
        got, rank = coefficients(n, u, v, p)
        expected = direct(n, u, v)
        if p:
            expected = [a % p for a in expected]
        if got != expected or (n == 23 and (rank != 5 or got[-1] != 30025)):
            raise ArithmeticError("sweep")
        runs.append(
            dict(
                n=n,
                u=u,
                v=v,
                prime=p or None,
                dimension=rank,
                coefficients=expected[1:],
            )
        )
    return runs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = dict(
        order=10, nonlinear_abdc=table(10), sweeps=sweep(), numerator_matrix=rational()
    )
    string = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.write:
        FILE.write_text(string, encoding="utf8", newline="\n")
    if FILE.read_text(encoding="utf8") != string:
        raise ArithmeticError("directional report")
    print(
        len(report["nonlinear_abdc"]),
        "nonzero nonlinear entries, three sweeps and four symbolic functions. SymPy",
        __version__,
    )


if __name__ == "__main__":
    main()
