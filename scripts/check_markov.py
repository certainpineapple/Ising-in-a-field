"""Rebuild path and stationary-chain certificates and the directional run table."""

from collections import defaultdict
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path
import sys

import contour_rows as cr
import junction_rotation as jr
import markov_rows as mr
from packed_perimeters import polynomials
from directional_mass import cylinder_error
from strip_bounds import bounds, decimal_end, half_log, magnetization
from test_junction_rotation import rotation_torus, spin_torus

FILE = Path(__file__).resolve().parents[1] / "output/checks/markov.json"


def interval(pair):
    return [str(decimal_end(v, bool(i), 24)) for i, v in enumerate(pair)]


def jet(values):
    return [[str(a), str(b)] for a, b in values]


def strip(q, z, w):
    cache = {}
    (l, _), (_, u) = bounds(w, q, z, bits=130, cache=cache)
    p = F(half_log(l, False, 30)), F(half_log(u, True, 30))
    m = magnetization(w, q, z, pairs=7, ratio=F(257, 256), bits=130, cache=cache)
    return p, m


def row(mode, q, z, n):
    if mode == "path":
        W, m0, values = jr.coefficients(q, z, n, limit=n + 1)
        outer = jr.enclosure(q, z, n, limit=n + 1)
        A, R, lam = jr.parameters(q, z)
        extra = dict(A=str(A), W=str(W), m0=str(m0))
    else:
        R, lam = mr.parameters(
            q, z if mode == "row" else mr.rational_root(z), mr.rational_root
        )
        extra = {}
        if mode == "row":
            values = mr.coefficients(q, lam, n)
            outer = mr.enclosure(q, q, z, n)
        else:
            values = cr.coefficients(lam, n)
            outer = cr.enclosure(q, z, n)
    w = 8 if mode == "path" else 9
    inner = strip(q, z, w)
    for (a, b), (l, u) in zip(outer, inner, strict=True):
        assert a < l <= u < b
    return dict(
        method=mode,
        q=str(q),
        z=str(z),
        degree=n,
        R=str(R),
        lam=str(lam),
        coefficients=jet(values),
        pressure=interval(outer[0]),
        magnetization=interval(outer[1]),
        width=w,
        strip_pressure=interval(inner[0]),
        strip_magnetization=interval(inner[1]),
        **extra,
    )


def table():
    tab = cr.plane(10)
    assert len(tab) == 305
    cold = defaultdict(F)
    for (a, r, s), value in tab.items():
        assert tab[a, s, r] == value and 2 * a >= r + s
        cold[a, r + s] += F(value, a)
    cold = {k: v for k, v in cold.items() if v}
    assert cold == polynomials(10)
    # Independent ordinary binomial convolution for both magnetic coefficients.
    for lam in (F(1, 7), F(4, 17)):
        checks = [[F(0), F(0)] for _ in range(11)]
        for j in range(1, 11):
            checks[j][0] = 2 * (-1) ** (j + 1) * lam**j / j
        for (a, d), val in cold.items():
            p, b = 2 * a - d, 2 * a + d
            for i in range(min(10 - d, p) + 1):
                for j in range(11 - d - i):
                    piece = (
                        val
                        * (1 - lam) ** (2 * d)
                        * comb(p, i)
                        * lam ** (p - i)
                        * comb(b + j - 1, j)
                        * (-lam) ** j
                    )
                    checks[d + i + j][0] += piece
                    checks[d + i + j][1] -= 2 * a * piece
        assert checks == cr.coefficients(lam, 10)
    return dict(
        columns=[
            "area",
            "horizontal_runs",
            "vertical_runs",
            "area_times_log_coefficient",
        ],
        rows=[[*k, v] for k, v in sorted(tab.items())],
        isotropic_nonzeros=len(cold),
    )


def torus():
    for q, z in ((F(1, 2), F(1, 2)), (F(3, 7), F(9, 10)), (F(1, 8), F(1, 3))):
        values, poly = rotation_torus(q, z)
        assert values == spin_torus(q, z)
        yield dict(
            q=str(q),
            z=str(z),
            normalized_spin_sum=str(values[0]),
            mean=str(values[1]),
            rotation_coefficients=list(map(str, poly)),
        )


def cylinder():
    q, zx, b, c = F(16, 33), F(2, 17), F(3, 11), F(1, 8)
    U, _ = mr.parameters(q, zx, mr.rational_root)
    assert c / (1 + c * c) == q * b / (1 + b * b)
    V = (b * b - c * c) / (1 - b * b * c * c)
    assert (U, V, U * V) == (F(17, 512), F(1, 17), F(1, 512))
    dp, dm = cylinder_error(6, U, V)
    return dict(
        q=str(q),
        z=str(zx * b * b),
        U=str(U),
        V=str(V),
        circumference=6,
        pressure_error=str(dp),
        magnetization_error=str(dm),
    )


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: check_markov.py [--write]")
    rows = [
        row("path", q, z, 3)
        for q, z in ((F(1, 2), F(1, 2)), (F(1, 16), F(1, 4)), (F(1, 16), F(1, 16)))
    ]
    for q in (F(9, 16), F(4, 21)):
        rows.extend((row("row", q, F(1, 4), 5), row("two", q, F(1, 16), 10)))
    report = dict(
        cylinder=cylinder(), torus=list(torus()), run_table=table(), enclosures=rows
    )
    if sys.argv[1:]:
        FILE.write_text(
            json.dumps(report, sort_keys=True, indent=2) + "\n",
            encoding="utf8",
            newline="\n",
        )
    assert json.loads(FILE.read_text(encoding="utf8")) == report
    print(
        "Run table",
        len(report["run_table"]["rows"]),
        "isotropic",
        report["run_table"]["isotropic_nonzeros"],
    )
    print(report["cylinder"])
    for r in rows:
        print(r["method"], r["q"], r["z"], r["pressure"], r["magnetization"])
