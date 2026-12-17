"""Check corner factorizations, supported cuts, pivot residues and series sweeps."""

import argparse
from fractions import Fraction as F
import json
from check_activity import ROOT, evaluate, require, read
import corner_exterior as exterior
import corner_cones as cones
from corner_sweep import Sweep, enumerate_box, quotient, step_box


def corners():
    q, X = F(3, 5), F(2, 7)
    cuts = [exterior.cuts_check(i) for i in range(1, 9)]
    pivots = [exterior.pivot_check(i) for i in range(1, 9)]
    for n in range(1, 5):
        require(exterior.make(n, q, X) == exterior.raw(n, q, X), ("spin corner", n))
    cone_cases = {}
    for a, b, c, s in [(3, 4, 5, F(2, 3)), (5, 12, 13, F(7, 8))]:
        key = f"q={F(a, c)}, X={s * s}"
        cone_cases[key] = [cones.check(n, a, b, c, s) for n in range(1, 6)]
    return {
        "cut_counts": cuts,
        "pivots_by_side": pivots,
        "spin_corner_max_side": 4,
        "cone_counts_by_side": cone_cases,
    }


def rectangles():
    rows = [[1, 0, 1, 2], [3, 1, 0, 1], [2, 1, 1, 1], [1, 1, 2, 2]]
    y = F(9, 25)
    exact = enumerate_box(rows, y, 17)
    mismatch = {}
    for t in range(2, 6):
        calc = Sweep(y, t)
        raw = calc.central(rows)
        first = next((i for i, c in enumerate(raw) if c != exact[i]), None)
        require(first == t, ("uncorrected", first, t))
        mismatch[str(t)] = first
        require(calc.solve(rows) == exact[: 2 * t], ("corrected", t))
    return {"first_uncorrected_error": mismatch, "exact": [str(k) for k in exact]}


def pressure(t):
    y = F(9, 25)
    prime = 1000003
    calc = Sweep(y, t, prime)
    J = calc.ratio(*step_box(t))
    d = quotient([i * c for i, c in enumerate(J)], J, prime)
    rows = read("pressure46.json", "rows")
    expected = [
        calc.cast(evaluate(row, y, 1, 2 * i)) for i, row in enumerate(rows[: 2 * t])
    ]
    require(d == expected, ("sweep", t))
    return {"largest_bond": max(map(len, calc.ranks)), "d": d}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O. These checks use assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = {"corners": corners(), "rectangle": rectangles()}
    print("Exact corner and enumeration comparisons passed.", flush=True)
    for t in [8, 12]:
        result = pressure(t)
        data[f"t={t}"] = result
        print(
            "Sweep",
            t,
            "order",
            2 * t - 1,
            "max rank",
            result["largest_bond"],
            flush=True,
        )
    target = ROOT / "output/checks/corners.json"
    if args.write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    require(data == json.loads(target.read_text(encoding="utf-8")), "report mismatch")
