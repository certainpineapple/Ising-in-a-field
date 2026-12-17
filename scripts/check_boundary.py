"""Verify the boundary run data and the two ways of bounding pressure.

The default reruns every modular expansion. --quick checks only the stored
field residues, the exact lift, identities and endpoint arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import prod
from pathlib import Path
from corner_boundary import check_leading, decode, make, recover
from corner_root import enclose
from corner_series import reference
from intervals import decimal

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "corner_boundary23.json"
REPORT = ROOT / "output" / "checks" / "boundary.json"


def run(quick):
    obj = json.loads(DATA.read_text(encoding="utf-8"))
    q, ratios = decode(obj)
    if (q, obj["k"], len(obj["fields"])) != (F(1, 2), 12, 5):
        raise ArithmeticError("unexpected example parameters")
    if not quick and make(q, 12, True) != obj:
        raise ArithmeticError("modular replay disagrees with stored data")
    _, f, d = recover(ratios)
    check_leading(f, q * q)
    if reference(q, 23) != d:
        raise ArithmeticError("pressure coefficients")
    fields = obj["fields"]
    primes = [field["prime"] for field in fields]
    result = {
        "q": str(q),
        "order": 23,
        "conditionals": len(ratios),
        "reconstruction_primes": primes[:-1],
        "product_bits": prod(primes[:-1]).bit_length(),
        "extra_prime": primes[-1],
        "final_dimensions": [field["ranks"][-1] for field in fields],
        "last_log_derivative": str(d[-1]),
        "bits": 104,
        "enclosures": [],
    }
    for x, rc, cc in [
        (F(1, 4), "5.14e-14", "1.61e-15"),
        (F(1, 2), "7.53e-7", "2.89e-8"),
        (F(9, 10), "0.158", "0.057"),
    ]:
        intervals = enclose(q, x, ratios, bits=104)
        for key, cap in [("p_root", rc), ("p_ratio", cc)]:
            l, h = intervals[key]
            if not 0 <= h - l < F(cap):
                raise ArithmeticError((x, key, "width"))
        result["enclosures"].append(
            {
                "X": str(x),
                "outward_decimal": {
                    key: [decimal(l, 22, False), decimal(h, 22, True)]
                    for key, (l, h) in intervals.items()
                },
                "width_upper": {
                    key: decimal(h - l, 24, True) for key, (l, h) in intervals.items()
                },
            }
        )
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__ or (args.quick and args.write):
        parser.error("use full replay without -O to write the report")
    result = run(args.quick)
    if args.write:
        REPORT.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    elif result != json.loads(REPORT.read_text(encoding="utf-8")):
        raise ArithmeticError("report mismatch")
    print("Verified 24 conditionals through order 23 and three pressure enclosures.")


if __name__ == "__main__":
    main()
