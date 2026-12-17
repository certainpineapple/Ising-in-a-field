"""Uniform bounds from a 101-point cut grid, without field sampling."""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
from intervals import decimal
from inverse_phases import Phase, free_chi
from inverse_bounds import bounds

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "phases.json"
cases = ["1/10", "1/5", "1/4", "1/3", "2/5", "41/100", "1/2", "7/10", "4/5", "9/10"]


def show(iv, places=32):
    return [decimal(iv[0], places, False), decimal(iv[1], places, True)]


def report():
    obj = {
        "order": 46,
        "grid_denominator": 100,
        "bits": 144,
        "zero_terms_limit": 8192,
        "uniform": [],
        "squares": [],
    }
    for name in cases:
        q = F(name)
        L = 4 if q == F(1, 2) else 0
        p = Phase(q, L=L).optimize(100)
        e = p.e
        if not (0 <= e < 1):
            raise ArithmeticError("invalid relative guarantee")
        dp, M = e / (1 - e), 2 * e / (1 - e)
        c, err = p.cut(p.r)
        if (c, err) != (p.C, e):
            raise ArithmeticError("cut mismatch")
        row = dict(
            q=name,
            phase="cold" if p.cold else "hot",
            radius=L,
            cut=str(p.r),
            endpoint=show(p.end),
            e_upper=decimal(e, 32, True),
            dp_relative=decimal(dp, 32, True),
            M_relative=decimal(M, 32, True),
        )
        print(q, p.r, row["dp_relative"], row["M_relative"])
        obj["uniform"].append(row)
    for name, L in [("1/2", 4), ("9/10", 5)]:
        q = F(name)
        S, B = free_chi(q, L)
        if not B < 1:
            raise ArithmeticError("no upper bound from the free square")
        interval = S, S / (1 - B)
        if name == "9/10":
            a, b = bounds(q, 1)["chi"]
            if not interval[0] <= a <= b <= interval[1]:
                raise ArithmeticError("endpoint disagreement")
        obj["squares"].append(
            dict(q=name, radius=L, S=str(S), B=str(B), chi=show(interval, 20))
        )
        print(q, L, "chi", *show(interval, 20))
    return obj


if __name__ == "__main__":
    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--write", action="store_true")
    args = pa.parse_args()
    data = report()
    if args.write:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if data != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
