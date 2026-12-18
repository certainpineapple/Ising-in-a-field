"""Use the ordinary fixed-K Lee-Yang disk with exactly the same inputs.

The two routes share the cold table, paired rational evaluation points, orders,
pole and Schur precision, auxiliary fields, dual search, and final verifier.
"""

from fractions import Fraction as F
from pathlib import Path
import json
import sys

from anchor_table import row
from four_anchors import imaginary_square, intersect_jets
from thermal_schur import exp_zero, zero_field
from two_temperatures import physical, data
from measure_certificate import verify
from strip_bounds import decimal_end

HERE = Path(__file__).resolve().parents[1] / "data" / "field_constraints"


def ordinary(b, w, n, bits=80, terms=25000, fixed=96):
    Y, _ = physical(F(b), F(w))
    _, field, _ = data(n)
    m = [F(1)]
    log_r = [F(0)]
    for j in range(1, n + 1):
        value = sum(c * Y**d for d, c in enumerate(field[j]))
        m.extend([F(0), -2 * j * value])
        log_r.extend([F(0), value + F(1, j)])
    m.append(F(0))
    log_r.append(F(0))
    a = zero_field(Y, terms, bits)[0] if terms else F(0)
    c = imaginary_square(Y, min(terms, 2 * bits + 64), bits)[0] if terms else F(0)
    return intersect_jets(
        [(F(0), m)],
        [(F(0), exp_zero(log_r))],
        F(w),
        Y,
        (a * a / 8, a * a / 8, c / 8),
        (a / 4, a / 4),
        bits,
        fixed,
    )


def make_table(ref):
    out = {**ref, "values": []}
    for item in ref["values"]:
        t = row(out["K"], item["H"], out["n"], item["N"], ordinary)
        out["values"].append(t)
    return out


def widths(r):
    a, b = map(F, r)
    return b - a


def compare(ref, baseline):
    for a, b in zip(ref["values"], baseline["values"], strict=True):
        assert a["H"] == b["H"] and a["N"] == b["N"]
        for key in ("p", "m"):
            assert max(F(a[key][0]), F(b[key][0])) <= min(F(a[key][1]), F(b[key][1]))
        print(
            a["H"],
            *(float(widths(a[key]) / widths(b[key])) for key in ("p", "m")),
            flush=True,
        )


def find_dual(table):
    from find_measure_bounds import suggest

    out = []
    for t in ("m", "p"):
        for s in (1, -1):
            for n in (2600, 2500, 2400, 2200, 3000, 1800):
                try:
                    c = suggest(table, t, s, points=n)
                except ArithmeticError:
                    continue
                out.append(dict(c, search_points=n))
                break
            else:
                raise ArithmeticError("no LP suggestion for this direction")
    return out


def main(rebuild=False):
    reference = json.loads((HERE / "anchor_table.json").read_text(encoding="utf-8"))
    path = HERE / "fixed_field_table.json"
    dual = HERE / "fixed_field_multipliers.json"
    if rebuild is True:
        table = make_table(reference)
        if table != json.loads(path.read_text(encoding="utf-8")):
            raise ArithmeticError("fixed temperature reconstruction differs")
        print("All 15 fixed-temperature rows agree.")
    table = json.loads(path.read_text(encoding="utf-8"))
    if "--search" in sys.argv:
        certs = find_dual(table)
        print(json.dumps(certs, indent=1))
        for c in certs:
            print("candidate", c["objective"], c["sign"], float(verify(table, c)))
    compare(reference, table)
    for c in json.loads(dual.read_text(encoding="utf-8")):
        print(
            c["objective"],
            c["sign"],
            decimal_end(verify(table, c), c["sign"] < 0, 15),
            flush=True,
        )


if __name__ == "__main__":
    main("--rebuild" in sys.argv)
