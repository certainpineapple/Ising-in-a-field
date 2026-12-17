"""Perimeter estimates, certificates for four weighted tails and a low-field example."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json

from intervals import decimal
from contour_area import area_counts, lattice_counts
from contour_tail import CUTOFF, finite, coarse, D, E
from contour_response import solve, uniform

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "output" / "checks" / "contours.json"
PARAM = ROOT / "data" / "contour_tail.json"
# q, small and large perimeter multipliers, bounds on S0..S3 and the three relative errors
TARGETS = [
    (
        "1/4",
        "21/20",
        "26/25",
        ["2.739e-9", "1.442e-7", "8.264e-6", "7.484e-4"],
        ["2.914e-7", "0.002132", "0.19512"],
    ),
    (
        "1/5",
        "103/100",
        "51/50",
        ["1.210e-13", "6.074e-12", "3.069e-10", "1.562e-8"],
        ["1.220e-11", "1.924e-7", "9.832e-6"],
    ),
    (
        "1/10",
        "101/100",
        "101/100",
        ["3.971e-24", "1.927e-22", "9.370e-21", "4.566e-19"],
        ["3.855e-22", "9.372e-17", "4.568e-15"],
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
    for row, (q0, t0, t2, cap, err) in zip(data, TARGETS):
        q, T, T2, s = [F(row[k]) for k in ("q", "T", "T2", "s")]
        if (q, T, T2, s) != (F(q0), F(t0), F(t2), F(73, 100)):
            raise ArithmeticError("parameters")
        sa = finite(c, q, T, row["radii"])
        sb = coarse(q, T2, s)
        x = T2 * q / (1 - s * E / 16)
        h, j = sums(x, 241)
        if h >= T2 - 1 or j >= D / E:
            raise ArithmeticError("perimeter sums")
        total, eps = uniform(q)
        if total != [v + w for v, w in zip(sa, sb)]:
            raise ArithmeticError("unexpected scaling")
        ratios = [eps[k] for k in ("M", "chi", "curvature")]
        if not all(0 < u < F(v) for u, v in zip(total + ratios, cap + err)):
            raise ArithmeticError(q0)
        obj["certificates"].append(
            dict(
                q=q0,
                large_perimeter_AB=up([h, j], 18),
                short=up(sa, 56),
                long=up(sb, 56),
                tails=up(total),
                relative=up(ratios),
            )
        )
    pt = solve(F(1, 5), F(999999, 1000000))
    obj["example"] = {
        k: [decimal(l, 27, False), decimal(r, 27, True)] for k, (l, r) in pt.items()
    }
    for k, l, r in [
        ("M", "0.99618176849500573709", "0.99618176849500819193"),
        ("p", "1.61117983546298685291951", "1.61117983546298685292074"),
    ]:
        if not F(l) < pt[k][0] <= pt[k][1] < F(r):
            raise ArithmeticError(k)
    return obj


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    obj = report()
    if args.write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    print("analytic AB", obj["at_5_over_16"])
    for row in obj["certificates"]:
        print(row["q"], row["large_perimeter_AB"], row["relative"])
    print(obj["example"]["p"], obj["example"]["M"])
