"""Generate rational witnesses or check the stored witnesses without floating SVD."""

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from check_activity import require
from intervals import decimal
import corner_doubling as cd
import corner_perron as cp

ROOT = Path(__file__).resolve().parents[1]
# kind, L, q, sqrt(1-q^2), X, D, steps or iterations, short period, grid precision
CASES = [
    ("square", 31, "3/5", "4/5", "1/10", 6, 4, 0, 480),
    ("square", 127, "3/5", "4/5", "9/10", 4, 6, 0, 1100),
    ("strip", 127, "3/5", "4/5", "9/10", 4, 30, 6, 1024),
    ("strip", 255, "3/5", "4/5", "9/10", 6, 42, 8, 1792),
    ("strip", 355, "3/5", "4/5", "9/10", 8, 46, 8, 2560),
    ("strip", 255, "5/13", "12/13", "9/10", 8, 46, 8, 2048),
    ("strip", 487, "3/5", "4/5", "9/10", 12, 60, 8, 4050),
]


def unpack(witness, length, rank, kind):
    require(len(witness) == length, "invalid length")
    cores = []
    last = 1
    for numerator, denominator in witness:
        require(type(denominator) is int and denominator > 0, "denominator")
        a = np.array(numerator, dtype=object)
        require(
            a.ndim == 4 and a.shape[:3] == (last, 2, 1 if kind == "strip" else 2),
            "invalid local shape",
        )
        require(all(type(v) is int for v in a.flat), "non-integer witness")
        last = a.shape[-1]
        require(1 <= last <= rank, "invalid bond dimension")
        cores.append((a, denominator))
    require(last == 1, "unclosed chain")
    return cores


def enclosure(x):
    return {
        "lower": decimal(x.l, 24, False),
        "upper": decimal(x.h, 24, True),
        "width_upper": decimal(x.h - x.l, 24, True),
    }


def run(i, generate):
    case = CASES[i]
    kind, L, qval, rval, xval, rank, steps, period, bits = case
    q, r, X = F(qval), F(rval), F(xval)
    path = ROOT / "data" / "transfer" / f"{kind}-{i + 1}.json.gz"
    tapes = [] if generate else json.loads(gzip.decompress(path.read_bytes()))
    counter = 0

    def witness(A, D, control):
        nonlocal counter
        if generate:
            propose = cd.propose if kind == "square" else cp.trial
            proposed = propose(A, D, control)
            tapes.append([[a.tolist(), den] for a, den in proposed])
        current = tapes[counter]
        counter += 1
        return unpack(current, len(A), D, kind)

    if kind == "square":
        p, m, left, right = cd.certificate(
            L, q, r, X, rank, steps, bits, factory=witness
        )
        diagnostic = {
            str(L + j): [
                {
                    "power": n,
                    "residual_relative_upper": decimal(res, 24, True),
                    "error_relative_upper": decimal(err, 24, True),
                }
                for n, res, err in data
            ]
            for j, data in enumerate((left, right))
        }
    else:
        p, m, checks, _, _ = cp.certificate(
            L, q, r, X, rank, steps, period, bits, factory=witness
        )
        diagnostic = {
            str(L + j): {
                "residual_over_R_upper": decimal(res, 24, True),
                "second_bound_over_R_upper": decimal(ratio, 24, True),
            }
            for j, (res, ratio) in enumerate(checks)
        }
    require(counter == len(tapes), "unused witnesses")
    if generate:
        path.parent.mkdir(exist_ok=True, parents=True)
        payload = json.dumps(tapes, separators=(",", ":")).encode("ascii")
        path.write_bytes(gzip.compress(payload, compresslevel=7, mtime=0))
    result = {
        "method": kind,
        "width": L,
        "q": qval,
        "X": xval,
        "rank": rank,
        "steps": steps,
        "period": period,
        "bits": bits,
        "p": enclosure(p),
        "M": enclosure(m),
        "file": path.relative_to(ROOT).as_posix(),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "checks": diagnostic,
    }
    print(i + 1, kind, L, "p", p.text(19), "M", m.text(17), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--generate",
        action="store_true",
        help="Replace all witnesses and intervals with new SVD proposals.",
    )
    parser.add_argument("--case", type=int, choices=range(1, len(CASES) + 1))
    args = parser.parse_args()
    dest = ROOT / "output/checks/transfer.json"
    if args.generate and args.case:
        parser.error("Regenerate all cases together.")
    if args.generate:
        values = [run(i, True) for i in range(len(CASES))]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(
            json.dumps(values, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    else:
        expected = json.loads(dest.read_text(encoding="utf-8"))
        require(len(expected) == len(CASES), "case count")
        for i in range(len(CASES)):
            if args.case is None or args.case == i + 1:
                require(run(i, False) == expected[i], ("certificate report", i + 1))
