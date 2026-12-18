"""Integer checks of all sign characters on a free rectangle and rational dyadic pressure intervals."""

import json
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path

from local_rotations import (
    density,
    get_jets,
    projected_derivative,
    schur,
    schur_bracket,
)
from rational_functions import log_interval
from rotation_filter import Grid
from test_rotation_filter import activity_coefficients

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "rotations.json"


def integer_determinant(grid, signs):
    """Return coefficients of det(I+z O), using an integral matrix for 16 times the conjugate."""
    n = grid.n
    u = [[int(i == j) for j in range(n)] for i in range(n)]
    # The rotations in one matching are disjoint. Double every fixed column as well.
    for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        v = [[2 * x for x in row] for row in u]
        for (i, j), s in zip(grid.edges, signs, strict=True):
            if (j % grid.w - i % grid.w, j // grid.w - i // grid.w) != (dx, dy):
                continue
            for src, dst in zip(u, v):
                dst[i] = src[i] - 3 * s * src[j]
                dst[j] = s * src[i] + src[j]
        u = v
    powers = u
    trace = [0]
    poly = [1]
    cols = list(zip(*u))
    for k in range(1, n + 1):
        trace.append(sum(powers[i][i] for i in range(n)))
        value = sum((-1) ** (j - 1) * trace[j] * poly[k - j] for j in range(1, k + 1))
        assert value % k == 0
        poly.append(value // k)
        if k < n:
            powers = [
                [sum(x * y for x, y in zip(row, col)) for col in cols] for row in powers
            ]
    result = [F(x, 16**k) for k, x in enumerate(poly)]
    assert result == result[::-1]
    return result


def clifford(grid, signs):
    # Coefficients of 2^m times the partial product in Z[sqrt(3)].
    w = {0: (1, 0)}
    for (i, j), sign in zip(grid.edges, signs, strict=True):
        new = {s: (3 * b, a) for s, (a, b) in w.items()}
        for s, (a, b) in w.items():
            t = s ^ (1 << i)
            change = ((s >> (i + 1)).bit_count() + (t >> (j + 1)).bit_count()) % 2
            t ^= 1 << j
            x, y = new.get(t, (0, 0))
            eps = sign * (-1) ** change
            new[t] = x + eps * a, y + eps * b
        w = new
    norm = [0] * (grid.n + 1)
    for mask, (a, b) in w.items():
        assert a * b == 0
        norm[mask.bit_count()] += a * a + 3 * b * b
    assert sum(norm) == 4 ** len(grid.edges)
    return [
        F(
            sum(
                (-1) ** i * comb(d, i) * comb(grid.n - d, k - i) * value
                for d, value in enumerate(norm)
                for i in range(k + 1)
            ),
            sum(norm),
        )
        for k in range(grid.n + 1)
    ]


def characters():
    grid = Grid(4, 3)
    signs = [tuple(map(int, x)) for x in grid.sign_representatives()]
    polys = []
    for pattern in signs:
        d = integer_determinant(grid, pattern)
        assert d == clifford(grid, pattern)
        polys.append(d)
    cut = [
        sum((((x >> a) ^ (x >> b)) & 1) << j for j, (a, b) in enumerate(grid.edges))
        for x in range(1 << grid.n)
    ]
    rows = []
    for count in range(len(grid.faces) + 1):
        for faces in combinations(range(len(grid.faces)), count):
            border = grid.boundary(faces)
            edges = sum(1 << e for e in border)
            marks = sum(1 << grid.marks[i] for i in faces)
            got = [F(0)] * (grid.n + 1)
            for s, poly in zip(signs, polys):
                sign = (-1) ** sum(s[e] < 0 for e in border)
                for j, x in enumerate(poly):
                    got[j] += x * sign / len(signs)
            pred = [F(0)] * (grid.n + 1)
            factor = F(3, 4) ** (len(border) // 2)
            for x, d in enumerate(cut):
                if not d & edges:
                    pred[(x ^ marks).bit_count()] += factor / 2 ** d.bit_count()
            assert got == pred
            rows.append(dict(faces=list(faces), coefficients=list(map(str, got))))
    return dict(
        q="1/2", box=[grid.w, grid.h], sign_representatives=len(signs), characters=rows
    )


def spectral_interval(q, z):
    # log((1+z)/(q sqrt(z))) minus the even-moment expansion of -log(1-xC).
    s = 16 * q * q * (1 - q * q) * z / (1 + z) ** 2
    assert 0 < s < 1
    n = 120
    a, b = log_interval((1 + z) ** 2 / (q * q * z))
    terms = sum(comb(2 * j, j) ** 2 * (s / 16) ** j / (2 * j) for j in range(1, n + 1))
    tail = s ** (n + 1) / (2 * (n + 1) * (1 - s))
    return a / 2 - terms - tail, b / 2 - terms


def log_bounds(a, b):
    scale = 2**80
    assert 1 <= a <= b <= 2
    lo = F((a * scale).__floor__(), scale)
    hi = F((b * scale).__ceil__(), scale)
    return log_interval(lo)[0], log_interval(hi)[1]


def outward(x, up):
    scale = 10**15
    y = (x * scale).__ceil__() if up else (x * scale).__floor__()
    assert y >= 0
    return f"{y // scale}.{y % scale:015}"


def dyadic():
    q = F(1, 2)
    order = 4
    depth = 9
    data = get_jets(q, order)
    coeff = projected_derivative(q, order, data)
    assert coeff == activity_coefficients(6, q, order)
    rows = []
    local = []
    for layer, jet in data:
        local.append(
            dict(
                b=layer.b,
                c=layer.c,
                parity=layer.parity,
                logarithmic_derivative=list(map(str, jet)),
                schur=list(map(str, schur(jet, layer.k))),
            )
        )
    for z in (F(1, 2), F(1, 8), F(1, 64)):
        base = spectral_interval(q, z)
        previous = None
        for k in range(1, order + 1):
            lo, hi = base
            lo -= 2 * z ** (2 ** (depth + 1) - 1) / 4**depth
            used = F(0)
            for layer, jet in data:
                if layer.k <= k:
                    d = density(layer)
                    a, b = log_bounds(
                        *schur_bracket(schur(jet[: k + 1], layer.k), layer.k, z)
                    )
                    lo -= d * b
                    hi -= d * a
                    used += d
            for j in range(depth):
                side = 2**j
                for b, c in ((side, side), (2 * side, side)):
                    first = b + c - 1
                    if first <= k:
                        continue
                    a = (1 - q * q) ** (b + c)
                    if min(b, c) > 1:
                        a *= q ** (2 * (b + c - 2))
                    x, y = log_bounds(*schur_bracket([a], first, z))
                    d = F(1, 2 * b * c)
                    used += d
                    lo -= d * y
                    hi -= d * x
            assert used == 1 - F(1, 4**depth)
            assert lo < hi
            if previous:
                assert previous[0] <= lo <= hi <= previous[1]
            previous = (lo, hi)
            rows.append(
                dict(
                    z=str(z), order=k, lower=outward(lo, False), upper=outward(hi, True)
                )
            )
    return dict(
        q=str(q),
        depth=depth,
        order=order,
        local=local,
        derivative=list(map(str, coeff)),
        intervals=rows,
    )


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: check_rotations.py [--write]")
    report = dict(free_box=characters(), pressure=dyadic())
    if sys.argv[1:]:
        REPORT.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf8",
            newline="\n",
        )
    assert json.loads(REPORT.read_text(encoding="utf8")) == report
    print("character polynomials", len(report["free_box"]["characters"]))
    for row in report["pressure"]["intervals"]:
        print(row)
