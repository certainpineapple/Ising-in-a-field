"""Exact row recurrences, finite determinant polynomials and separate numerical examples."""

from fractions import Fraction as F
from itertools import product
from math import comb, gcd, lcm, log
from pathlib import Path
import json
import sys

from chain_exclusion import det
from polar_rotations import first_two, tilt, radius
from polar_series import coefficients, evaluate, parameters, modes, winding
from rational_functions import rational_root

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "midpoint.json"


def exact_rows():
    q, c = F(32, 45), F(1, 3)
    lam, gamma, a = modes(q, c, rational_root)
    assert (lam, gamma, a) == (F(143, 135), F(7, 143), F(1, 4))
    rows = []
    for m in range(3, 7):
        _, p, M = coefficients(q, c, m, m, rational_root)
        _, full, mag = coefficients(q, c, m, m + 1, rational_root)
        assert p[:m] == full[:m] and M[:m] == mag[:m]
        assert p[1] == F(625, 2601) and M[0] == F(15, 17)
        diff = p[m] - full[m]
        assert diff == winding(q, c, m, rational_root) > 0
        x = (1 + gamma**2) / (1 - gamma**2)
        variance = ((1 / c - c) * a / (1 + a * a)) ** 2
        legendre = sum(
            comb(m - 1, j) ** 2 * (x - 1) ** (m - 1 - j) * (x + 1) ** j
            for j in range(m)
        ) / 2 ** (m - 1)
        assert diff == variance**m * legendre / m
        rows.append(
            dict(
                circumference=m,
                pressure_from_1=list(map(str, p[1:])),
                magnetization_from_0=list(map(str, M)),
                next_pressure_m=str(full[m]),
                next_magnetization_m=str(mag[m]),
                difference=str(diff),
            )
        )
    return dict(q=str(q), c=str(c), lam=str(lam), gamma=str(gamma), a=str(a), rows=rows)


def rational_layers(q, r, c, omega):
    # Width two, vertical period four. Sites are numbered x + 2 y.
    n = 8
    mat = [[F(0)] * (2 * n) for _ in range(2 * n)]
    pairs = []
    for offset, dy, dx, sign in ((0, 1, -1, -1), (n, -1, 1, 1)):
        U = [[F(i == j) for j in range(n)] for i in range(n)]
        for y in range(4):
            x = y % 2
            if 0 <= x + dx < 2:
                i = x + 2 * y
                j = i + dx
                U[i][i] = U[j][j] = q
                U[i][j] = r
                U[j][i] = -r
        for y in range(4):
            i = y % 2 + 2 * y
            j = y % 2 + 2 * ((y + dy) % 4)
            pairs.append((i + offset, j + offset))
            for a, k, s in ((i, j, 1), (j, i, -1)):
                row = mat[offset + a]
                row[offset + a] = F(1)
                row[offset + k] = s * c * omega
                for col in range(n):
                    row[n - offset + col] = sign * (
                        c * U[a][col] + s * omega * U[k][col]
                    )
    return mat, pairs


def disk_certificate(poly, R):
    # No zero in the closed unit disk for F(v/R).
    p = [x / R**i for i, x in enumerate(poly)]
    denominator = lcm(*(x.denominator for x in p))
    a = [int(x * denominator) for x in p]
    margins = []
    while len(a) > 1:
        assert abs(a[0]) > abs(a[-1])
        margins.append(str(F(abs(a[-1]), abs(a[0]))))
        a = [a[0] * x - a[-1] * y for x, y in zip(a, a[::-1])][:-1]
        common = gcd(*a)
        a = [x // common for x in a]
    assert a[0] != 0
    return margins


def exact_interpolation():
    q, r, t, c, s, b = F(21, 29), F(20, 29), F(13, 35), F(49, 195), F(25, 91), F(1, 100)
    z = t * t
    rho = s * s
    norm = 1 + c * c * rho
    assert (
        q * q + r * r == 1 and c * (1 + rho) == q * t * norm and c * c + rho == z * norm
    )
    R = (2 * b + rho - b * b) / (1 - b) ** 2
    assert 0 < b < s and rho < R < z < 1
    mats = []
    for u in (b, s, -s):
        mat, pairs = rational_layers(q, r, c, u)
        mats.append(mat)
    denom = lcm(*(v.denominator for mat in mats for row in mat for v in row))
    tables = [[[int(v * denom) for v in row] for row in mat] for mat in mats]
    sums = [0] * 9
    for choices in product(range(3), repeat=8):
        rows = [None] * 16
        for (i, j), which in zip(pairs, choices):
            rows[i] = tables[which][i].copy()
            rows[j] = tables[which][j].copy()
        sums[8 - choices.count(0)] += det(rows)
    mix = [F(a, 2**j * denom**16) for j, a in enumerate(sums)]
    poly = [
        sum(mix[j] * comb(8 - j, k - j) * (-1) ** (k - j) for j in range(k + 1))
        for k in range(9)
    ]
    assert sum(poly) == mix[-1]
    spins = F(0)
    edges = [(i, (i + 2) % 8) for i in range(8)] + [(i, i + 1) for i in range(0, 8, 2)]
    for x in range(256):
        diff = sum(((x >> i) ^ (x >> j)) & 1 for i, j in edges)
        spins += z ** x.bit_count() * q**diff
    assert sum(poly) == norm**8 * spins
    ratios = disk_certificate(poly, R)
    assert max(map(F, ratios)) < F(544, 1000)
    return dict(
        q=str(q),
        c=str(c),
        r=str(r),
        t=str(t),
        rho=str(rho),
        b=str(b),
        R=str(R),
        width=2,
        period=4,
        configurations=3**8,
        normalized_spin_partition=str(spins),
        source_zero_coefficients=list(map(str, poly)),
        ratios=ratios,
    )


def numerical():
    half = log(2) / 2
    rows = []
    for K, H in ((half, half), (0.04, 0.4)):
        p, M, dp, dM = evaluate(K, H, 12)
        _, c, rho, b = tilt(K, H)
        assert rho == parameters(K, H)[2]
        p0, c1, c2 = first_two(K, H, 32, b=b)
        rows.append(
            dict(
                K=K,
                H=H,
                rho=rho,
                chain_order=12,
                pressure=p,
                magnetization=M,
                pressure_truncation=dp,
                magnetization_truncation=dM,
                b=b,
                R=radius(c, rho, b),
                grid=32,
                P0=p0,
                C1=c1,
                C2=c2,
            )
        )
    return rows


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: check_midpoint.py [--write]")
    report = dict(
        rows=exact_rows(), finite=exact_interpolation(), numerical_only=numerical()
    )
    if sys.argv[1:]:
        REPORT.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf8",
            newline="\n",
        )
    stored = json.loads(REPORT.read_text(encoding="utf8"))
    for key in ("finite", "rows"):
        assert stored[key] == report[key]
    for a, b in zip(stored["numerical_only"], report["numerical_only"], strict=True):
        assert a.keys() == b.keys()
        assert all(abs(a[k] - b[k]) <= 1e-12 for k in a)
    print(
        "exact winding",
        [(row["circumference"], row["difference"]) for row in report["rows"]["rows"]],
    )
    print("exact determinant configurations", report["finite"]["configurations"])
    print(
        "R",
        report["finite"]["R"],
        "largest reduction ratio",
        float(max(map(F, report["finite"]["ratios"]))),
    )
    print(report["numerical_only"])
