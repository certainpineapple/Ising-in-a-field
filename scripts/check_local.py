"""Verify rational local trials and combine them with separate strip upper bounds."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from check_activity import require
from intervals import decimal
from corner_verify import verify
from corner_magnetic import from_upper_pressure

ROOT = Path(__file__).resolve().parents[1]


def check():
    strip = json.loads(
        (ROOT / "output/checks/transfer.json").read_text(encoding="utf-8")
    )
    groups = []
    for case, name in ((5, "corner_trials"), (7, "corner_magnetic_trials")):
        row = strip[case - 1]
        upper = F(row["p"]["upper"])
        data = json.loads((ROOT / f"data/{name}.json").read_text(encoding="utf-8"))
        group = {"upper_from_transfer_case": case, "trials": []}
        for trial in data:
            require((trial["q"], trial["X"]) == (row["q"], row["X"]), "parameters")
            lower = verify(trial)
            require(lower <= upper, "pressure interval")
            lo, hi = from_upper_pressure(trial, upper)
            require(
                hi >= F(row["M"]["lower"]) and lo <= F(row["M"]["upper"]),
                "magnetization and strip checks disagree",
            )
            group["trials"].append(
                {
                    "D": trial["D"],
                    "p_lower": decimal(lower, 30, False),
                    "p_upper": row["p"]["upper"],
                    "p_width_upper": decimal(upper - lower, 30, True),
                    "M_lower": decimal(lo, 20, False),
                    "M_upper": decimal(hi, 20, True),
                    "M_width_upper": decimal(hi - lo, 20, True),
                }
            )
        groups.append(group)
        print(case, group["trials"][-1])
    return groups


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = check()
    path = ROOT / "output/checks/local.json"
    if args.write:
        path.write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    require(
        json.loads(path.read_text(encoding="utf-8")) == report, "local report mismatch"
    )
