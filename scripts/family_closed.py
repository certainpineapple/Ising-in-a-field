"""Exact direction evaluation from graded numerators."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import json
from layer_algebra import choose

ROOT = Path(__file__).resolve().parents[1] / "data"


@lru_cache(None)
def numerators():
    return json.loads((ROOT / "family_numerators.json").read_text("utf8"))["layers"]


@lru_cache(None)
def extract(j, d, e, n):
    if n < abs(e) or (n - e) % 2:
        return 0
    a, b = (n + e) // 2, (n - e) // 2
    t = F(2 * d - 2 * j - 3, 2)
    return sum(
        (-1) ** l * choose(F(1 - 4 * j, 2), l) * choose(t, a - l) * choose(t, b - l)
        for l in range(min(a, b) + 1)
    )


@lru_cache(None)
def thermal(j, d, e):
    """Return Y^(j+2-2d) (1-Y)^(1-2d) [t^d eta^e] F_j in ascending Y."""
    m = j // 4
    if j < 0 or j >= len(numerators()):
        raise ValueError("grade unavailable")
    out = [F(0)] * (3 * j + 2)
    if d < -m or abs(e) > d + 2 * m or (e - d) % 2:
        return tuple(out)
    data = numerators()[j]
    for r, row in enumerate(data["rows"][: d + m + 1]):
        for b, A in row.items():
            b = int(b)
            c = sum(
                comb(b, v) * extract(j, d, e - b + 2 * v, d + m - r)
                for v in range(b + 1)
            )
            if c:
                for i, t in enumerate(A):
                    if t:
                        out[i] += F(c * t, data["denominator"])
    return tuple(out)


def direction(j, i, h, y):
    """Actual coefficient of Phi at order 2(|i|+|h|)-1+j, after reflection."""
    d = abs(i) + abs(h)
    y = F(y)
    if not 0 < y < 1:
        raise ValueError("require 0<Y<1")
    return (
        y ** (2 * d - 2 - j)
        * (1 - y) ** (2 * d - 1)
        * sum(c * y**r for r, c in enumerate(thermal(j, d, abs(h) - abs(i))))
    )


def check(table):
    totals = []
    for j, a in enumerate(numerators()):
        top = 7 * j + 2 + j // 4
        if len(a["rows"]) != top + 1:
            raise ArithmeticError("degree")
        row = [0] * (3 * j + 2)
        for h in range(j + 2):
            row[2 * j + h] = a["denominator"] * (-1) ** h * comb(j + 1, h)
        if a["rows"][top] != {str(j + 2): row, str(j): [-v for v in row]}:
            raise ArithmeticError("leading coefficient")
        counts = [0, 0]
        for d in range(-(j // 4), table["D"] + 1):
            n = 2 * d - 1 + j
            if n < 0:
                continue
            for e in range(d % 2, d + 2 * (j // 4) + 1, 2):
                target = table["layers"][j].get(f"{d},{e}", [0] * (3 * j + 2))
                if [t * factorial(n) for t in thermal(j, d, e)] != target:
                    raise ArithmeticError((j, d, e))
                counts[int(d > 7 * j + 2)] += 1
        totals.append(counts)
    return totals


if __name__ == "__main__":
    print(
        "angular classes, fitting range and outside",
        check(json.loads((ROOT / "family32.json").read_text("utf8"))),
    )
