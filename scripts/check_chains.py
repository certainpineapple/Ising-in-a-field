"""Perimeter estimates, certificates for four weighted tails and signed moment tests."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json

from intervals import decimal
from contour_area import area_counts, lattice_counts
from contour_tail import CUTOFF, finite, coarse, D, E
from contour_square import verify
from chain_log import certify, majorant, nodes
from chain_exclusion import exclusion, proof, shifted
from polynomials import series_table

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "data" / "checks.json"
PARAM = ROOT / "data" / "contour_tail.json"
# q, small and large perimeter multipliers, bounds on S0..S3
TARGETS = [
    (
        "1/4",
        "21/20",
        "26/25",
        ["2.739e-9", "1.442e-7", "8.264e-6", "7.484e-4"],
    ),
    (
        "1/5",
        "103/100",
        "51/50",
        ["1.210e-13", "6.074e-12", "3.069e-10", "1.562e-8"],
    ),
    (
        "1/10",
        "101/100",
        "101/100",
        ["3.971e-24", "1.927e-22", "9.370e-21", "4.566e-19"],
    ),
]


def sums(x, h):
    y = 3 * x
    counts = dict(lattice_counts(h - 1))
    a = sum(x**k * c / 2 for k, c in counts.items()) + F(2, 3) * y**h / (1 - y)
    b = sum(x**k * c * k / 32 for k, c in counts.items()) + y**h * (h + y / (1 - y)) / (
        24 * (1 - y)
    )
    return a, b


def up(values, n=35):
    return [decimal(x, n, True) for x in values]


def report():
    a, b = sums(F(5, 16), 201)
    if a >= F(3, 32) or b >= F(1, 17):
        raise ArithmeticError("analytic decay test")
    c = area_counts(CUTOFF)
    obj = {
        "at_5_over_16": up([a, b], 18),
        "areas": [
            dict(
                length=k,
                total=2 * sum(v) - v[0],
                maximal_area_count=v[-1],
                sha256=sha256(",".join(map(str, v)).encode("ascii")).hexdigest(),
            )
            for k, v in c.items()
            if k >= 4
        ],
        "certificates": [],
    }
    data = json.loads(PARAM.read_text(encoding="utf8"))
    if len(data) != 3:
        raise ValueError("expected three parameter sets")
    for row, (q0, t0, t2, cap) in zip(data, TARGETS):
        q, T, T2, s = [F(row[k]) for k in ("q", "T", "T2", "s")]
        if (q, T, T2, s) != (F(q0), F(t0), F(t2), F(73, 100)):
            raise ArithmeticError("parameters")
        sa = finite(c, q, T, row["radii"])
        sb = coarse(q, T2, s)
        x = T2 * q / (1 - s * E / 16)
        h, j = sums(x, 241)
        if h >= T2 - 1 or j >= D / E:
            raise ArithmeticError("perimeter sums")
        total = [v + w for v, w in zip(sa, sb)]
        if not all(0 < u < F(v) for u, v in zip(total, cap)):
            raise ArithmeticError(q0)
        obj["certificates"].append(dict(q=q0, large_perimeter_AB=up([h,j],18),
                                        short=up(sa), long=up(sb), tails=up(total)))
    table, low, small, large = verify()
    if table != series_table()[:37] or 2*(low-small-large) <= F("0.28"):
        raise ArithmeticError("angular density")
    obj["degree_36"] = dict(lower=decimal(low, 18, False), tails=up([small, large], 18),
                            slope=decimal(2*(low-small-large),18,False))
    obj["minors"] = []
    for r, h in [(7,F(0)), (16,F(0)), (24,F(3,2))]:
        p = exclusion(r)
        lo, hi = proof(r, polynomial=p)
        v = shifted(p,h)
        obj["minors"].append(dict(size=r, degree=len(p)-1,
            negative=sum(x<0 for x in v), positive=sum(x>0 for x in v),
            q=up([lo, hi],14), polynomial=list(map(str,p))))
    g, s, n = certify()
    if len(nodes)!=23 or g<=F("5.33e-9") or s<=F("9.36e-5") or n!=64:
        raise ArithmeticError("log moment")
    obj["log_test"] = dict(nodes_over_10_to_10=nodes, polynomial=list(map(str,majorant())),
                           gap=decimal(g,21,False), derivative=decimal(s,21,False), intervals=n)
    return obj


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    obj = report()
    if parser.parse_args().write:
        REPORT.write_text(json.dumps(obj,indent=2)+"\n",encoding="utf8",newline="\n")
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("certificate mismatch")
    print("Contour tests and",len(obj["areas"]),"walk tables agree.")
    print("Slope",obj["degree_36"])
    print("Minor degrees",[row["degree"] for row in obj["minors"]])
    print("Log moment gap",obj["log_test"]["gap"])
