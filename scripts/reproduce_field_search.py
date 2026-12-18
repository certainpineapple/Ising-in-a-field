"""Optional replay of the floating-point searches.

The independent checks of the stored rational data do not call these solvers.
Different LP or numerical library versions may suggest different candidates.
"""

import json

import highspy
import numpy

from check_field_constraints import KEYS, read
from find_measure_bounds import suggest
from fixed_field_comparison import find_dual
from measure_witness import search
from search_moment_witness import run


def main():
    print("HiGHS", highspy.Highs().version(), "NumPy", numpy.__version__)
    curve, fixed = read("anchor_table"), read("fixed_field_table")
    generators = [
        ("measure_multipliers", lambda: [suggest(curve, t, s) for t, s in KEYS]),
        ("fixed_field_multipliers", lambda: find_dual(fixed)),
        ("fixed_field_witness", lambda: search(fixed)),
        ("moment_witness", run),
    ]
    changed = []
    for stem, propose in generators:
        proposed = json.loads(json.dumps(propose()))
        if proposed != read(stem):
            changed.append(stem)
        else:
            print(stem, "matches after JSON serialization", flush=True)
    if changed:
        raise ValueError("Different numerical suggestions for " + ", ".join(changed))


if __name__ == "__main__":
    main()
