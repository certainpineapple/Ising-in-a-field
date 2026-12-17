"""Reproduce the rational field enclosures and temperature series."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json
from intervals import decimal
from inverse_bounds import bounds
from inverse_chi import chi_series, checksum, public_0_26
from pressure_inverse import load_table, evalpoly

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "inverse.json"


def report():
    c = chi_series(load_table())
    if checksum(c[:27]) != public_0_26:
        raise ArithmeticError("OEIS prefix")
    result = dict(
        chi=c, prefix_sha256=public_0_26, chi_sha256=checksum(c), intervals=[]
    )
    for q, y in [
        (F(9, 10), F(999999, 10**6)),
        (F(9, 10), F(1)),
        (F(4, 5), F(9999, 10**4)),
        (F(1, 2), F(1, 2)),
    ]:
        r = bounds(q, y)
        row = dict(q=str(q), y=str(y), cap_upper=decimal(r["cap"], 16, True), N=46)
        for name in ("J0", "p", "dp", "v", "M", "chi"):
            if name in r:
                l, h = r[name]
                row[name] = [decimal(l, 36, False), decimal(h, 36, True)]
        if "chi" in row:
            t = (1 - q) / (1 + q)
            z = evalpoly(c, t)
            if not r["chi"][0] <= z <= r["chi"][1]:
                raise ArithmeticError("partial sum")
            row["chi_partial_sum"] = str(z)
            row["t"] = str(t)
        result["intervals"].append(row)
    return result


if __name__ == "__main__":
    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--write", action="store_true")
    obj = report()
    if pa.parse_args().write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    print(
        "verified",
        len(obj["intervals"]),
        "field cases and",
        len(obj["chi"]),
        "susceptibility coefficients, first 27 against the OEIS digest",
    )
