"""Create new two-matrix trials in build/ without modifying the published data."""

import argparse
from fractions import Fraction as F
import json
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from check_activity import require
from corner_cb import seed, lower
from corner_verify import verify
from intervals import decimal

ROOT = Path(__file__).resolve().parents[1]


def propose(width, steps, ranks):
    q, r, x = F(3, 5), F(4, 5), F(9, 10)
    candidates = []
    for d in ranks:
        A = seed(width, d, steps, q, r, x)
        witness = {}
        p, _ = lower(A, q, r, x, bits=50, witness=witness)
        require(verify(witness) == p, ("local lower bound", d))
        print(
            "width", width, "matrix size", d, "lower", decimal(p, 30, False), flush=True
        )
        candidates.append(witness)
    output = ROOT / f"build/proposed-{width}.json"
    output.parent.mkdir(exist_ok=True)
    output.write_text(
        json.dumps(candidates, indent=1) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=("small", "wide", "both"), default="both")
    args = parser.parse_args()
    if args.group != "wide":
        propose(39, 36, [1, 2, 3, 4, 5, 6, 8])
    if args.group != "small":
        propose(77, 60, [8, 10, 12, 14, 16])
