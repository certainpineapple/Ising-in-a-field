"""Check integer character sums, bound a dimer correction and separate the conditional comparison."""

import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

import mpmath as mp
import numpy as np

from block_projection import single_bond, critical_gain
from rational_functions import log_interval
from screening import constants
from shared_sign_codes import (
    coefficients,
    conditional_plasma,
    enumerate_codes,
    graph_sources,
)
from strip_bounds import bounds

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "sign_codes.json"


def code_moments():
    # Free three-by-two box. Integer weights for q = 1/2 and v = 1/3.
    edges = ((0, 1), (2, 3), (4, 5), (0, 2), (1, 3), (2, 4), (3, 5))
    masks = range(64)
    weights = [
        2 ** sum(((x >> i) ^ (x >> j)) & 1 == 0 for i, j in edges) for x in masks
    ]
    spin_sums = [
        sum(a * (-1) ** (x & s).bit_count() for x, a in enumerate(weights))
        for s in masks
    ]
    den = sum(weights) * 3**6
    assert all(x >= 0 for x in spin_sums)
    bits, _, corr = graph_sources(3, 2, np.log(2) / 2)
    _, values = enumerate_codes(bits, coefficients(bits, corr, 1 / 3), 2)
    result = {}
    for index, (name, flip, power_flip) in enumerate(
        (("partition", 0, 0), ("spin", 1, 0), ("aligned", 0, 1))
    ):
        a = [
            spin_sums[s ^ flip] * 3 ** (6 - (s ^ power_flip).bit_count()) for s in masks
        ]
        totals = [
            4
            * sum(
                a[s]
                for s in masks
                if not ((s & i).bit_count() % 2 or (s & j).bit_count() % 2)
            )
            for j in masks
            for i in masks
        ]
        np.testing.assert_allclose(
            values[:, index], np.array(totals) / den, rtol=0, atol=1e-12
        )
        mean = F(sum(totals), len(totals) * den)
        var = F(sum(t * t for t in totals), len(totals) * den**2) - mean**2
        assert mean == F(sum(a) + 3 * a[0], den)
        assert var == F(3 * sum(t * t for t in a[1:]), den**2)
        result[name] = {"mean": str(mean), "variance": str(var)}
    return dict(
        box=[3, 2],
        rows=2,
        matrices=len(totals),
        spin_sum=sum(weights),
        denominator=den,
        moments=result,
    )


def decimal_pair(a, b):
    scale = 10**15
    assert a <= b
    return [
        str(F((a * scale).__floor__(), scale)),
        str(F((b * scale).__ceil__(), scale)),
    ]


def bond():
    k = 100
    w = F(240, 289) ** 2
    d = F(9, 250)

    def coeff(j):
        return F(comb(2 * j, j) ** 2, 16**j)

    partial = sum(coeff(j) * w**j / (4 * j) for j in range(1, k + 1))
    tail = coeff(k) * w ** (k + 1) / (4 * (k + 1) * (1 - w))
    a, b = log_interval(F(17, 4) * F(5, 2))
    baseline = ((a - partial - tail) / 2, (b - partial) / 2)
    corrected = tuple(x + y / 4 for x, y in zip(baseline, log_interval(1 - d)))
    low, high = bounds(10, F(1, 2), F(1, 2))
    strip = (log_interval(low[0])[0] / 2, log_interval(high[1])[1] / 2)
    assert strip[1] < corrected[0] < corrected[1] < baseline[0]
    with mp.workdps(40):
        for x, (a, b) in zip(
            single_bond(mp.log(2) / 2, mp.log(2) / 2), (baseline, corrected)
        ):
            assert (
                mp.mpf(a.numerator) / a.denominator
                <= x
                <= mp.mpf(b.numerator) / b.denominator
            )
    return dict(
        d=str(d),
        terms=k,
        baseline=decimal_pair(*baseline),
        corrected=decimal_pair(*corrected),
        strip10=decimal_pair(*strip),
    )


def comparison():
    with mp.workdps(40):
        A = constants(mp.mp.dps)[0]
        c, l = mp.mpf("1.048"), mp.mpf("2.9")
        gain = critical_gain(c, l, A)
        a, z, m, p, u = conditional_plasma()
        assert abs(A - a) < mp.mpf("1e-36")
        projected = 8 * (c + p * c ** (-mp.mpf(8) / 7) - gain) / 15

        def fmt(x):
            return mp.nstr(x, 18)

        return dict(
            c=fmt(c),
            side=fmt(l),
            A=fmt(A),
            gain=fmt(gain),
            conditional_on_plasma_formula=dict(
                activity=fmt(z),
                mass=fmt(m),
                pressure=fmt(p),
                unprojected_amplitude_rhs=fmt(u),
                projected_amplitude_rhs=fmt(projected),
            ),
        )


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: check_sign_codes.py [--write]")
    report = dict(
        exact_codes=code_moments(),
        rational_intervals=bond(),
        numerical_only=comparison(),
    )
    body = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if sys.argv[1:]:
        REPORT.write_text(body, encoding="utf8", newline="\n")
    if json.loads(REPORT.read_text(encoding="utf8")) != report:
        raise SystemExit("report differs")
    print(body)
