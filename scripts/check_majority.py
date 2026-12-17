"""Rebuild the two-end polynomial estimates and the majority probability checks."""

from fractions import Fraction as F
from math import comb
import json
from pathlib import Path
from intervals import decimal
from pressure_inverse import evalpoly, series_table
from chain_anchor import results, envelope, solve
from majority import enclose, distribution
from response_positive import certify, WITNESS

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "majority.json"


def interval(pair, places):
    l, h = pair
    if l > h:
        raise ArithmeticError("empty interval")
    return [decimal(l, places, False), decimal(h, places, True)]


def direct_rows():
    # Use each coefficient of the raw pressure table separately.
    data = series_table()
    for m in range(1, 47):
        row = [0] * (2 * m + 1)
        for j in range(1, m + 1):
            c = j * j * comb(2 * m, m + j)
            for i, w in enumerate(data[j]):
                if w:
                    for k in range(2 * m - i + 1):
                        row[k] += c * w * comb(2 * m - i, k)
        if any(row[: m - 1] + row[2 * m - 1 :]):
            raise ArithmeticError("vanishing orders")
        yield row[m - 1 : 2 * m - 1]


def report():
    out = {}
    anchor = {}
    scale = 48**3 * 256 * results()[F(1, 4)][0]
    if scale >= F("0.1844"):
        raise ArithmeticError("anchor slope")
    out["normalized_slope_cost_upper"] = decimal(scale, 22, True)
    for k, Dmax, zmax, cmax in [
        (4, "5.777e-8", "1.491e-5", "2.236e-5"),
        (5, "5.910e-13", "3.706e-10", "5.558e-10"),
        (10, "6.142e-24", "6.143e-20", "9.214e-20"),
    ]:
        q = F(1, k)
        d, z = envelope(q)
        if not (d < F(Dmax) and z < F(zmax) and 3 * z / 2 < F(cmax)):
            raise ArithmeticError("response")
        bounds = solve(q, F(999999, 1000000))
        anchor[str(q)] = dict(
            D_upper=decimal(d, 33, True),
            Z_upper=decimal(z, 32, True),
            chi_relative_upper=decimal(3 * z / 2, 32, True),
            at_y_0_999999={key: interval(val, 27) for key, val in bounds.items()},
        )
    out["anchor"] = anchor
    rows, gap = certify()
    if rows != list(direct_rows()):
        raise ArithmeticError("integer polynomials")
    out["H_m"] = rows
    out["gap_lower"] = decimal(gap, 20, False)
    out["path_states"] = len(
        json.loads(WITNESS.read_text(encoding="utf8"))["rows"][0]["w"]
    )
    examples = {}
    for q in map(F, ["1/5", "1/4", "2/5", "1/2", "29/50", "9/10"]):
        v = 1 / q**2 - 1
        p, tail = distribution(q)
        for m, (r, mass) in enumerate(zip(rows, p), 1):
            a = (
                2
                * v ** (m - 1)
                * evalpoly(r, v)
                / (m * m * comb(2 * m, m) * (1 + v) ** (2 * m))
            )
            if a != mass:
                raise ArithmeticError("majority mass")
        examples[str(q)] = dict(
            tail=interval((tail, tail), 25),
            at_y_two_thirds={
                key: interval(val, 25) for key, val in enclose(q, F(2, 3)).items()
            },
        )
    out["majority"] = examples
    return out


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    r = report()
    if a.write:
        REPORT.write_text(json.dumps(r, indent=2) + "\n", encoding="utf8", newline="\n")
    if r != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    print(
        "anchor cost",
        r["normalized_slope_cost_upper"],
        "temperatures",
        len(r["anchor"]),
    )
    print(
        "positive coefficients",
        sum(map(len, r["H_m"])),
        "state count",
        r["path_states"],
        "gap",
        r["gap_lower"],
    )
    print("probabilities from both tables", len(r["majority"]) * 46)
