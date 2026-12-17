"""Rebuild field residues before checking the two observables.

Use --quick only to check the stored lift, table agreement and endpoint arithmetic.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
from corner_values import bounds, verify
from intervals import decimal

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "corner_words47.json"
REPORT = ROOT / "output" / "checks" / "moments.json"


def comparison(q, coeff):
    rows = json.loads((ROOT / "data" / "pressure46.json").read_text(encoding="utf-8"))[
        "rows"
    ]
    if len(rows) != 47 or len(coeff) != 48:
        raise ArithmeticError("unexpected orders")
    for i in range(1, 47):
        if coeff[i] != sum(c * q ** (2 * j) for j, c in enumerate(rows[i])):
            raise ArithmeticError(("pressure polynomial", i))


def rebuild(q, obj):
    from corner_words import Words

    for field in obj["fields"]:
        w = Words(q, obj["k"], field["prime"])
        z, hist = w.solve()
        if (
            z != field["residues"]
            or w.lengths != field["reach"]
            or list(map(len, hist)) != field["dimensions"]
        ):
            raise ArithmeticError(("bad modular trace", field["prime"]))
        print("rebuilt", field["prime"], "rank", max(field["dimensions"]), flush=True)

    # Use the parameter in the separate environment recursion for this comparison.
    other = json.loads(
        (ROOT / "output" / "checks" / "series.json").read_text(encoding="utf-8")
    )
    case = next(
        d for d in other["cases"] if d["t"] == 24 and not d["squared_environment"]
    )
    if (
        F(other["q"]) != F(3, 5)
        or case["modulus"] != 1000003
        or len(case["coefficients"]) != 47
    ):
        raise ArithmeticError("wrong comparison parameters")
    z, _ = Words(F(3, 5), 12, 1000003).solve()
    if [str(a) for a in z[1:]] != case["coefficients"]:
        raise ArithmeticError("word and environment residues disagree")
    print("independent subspace selection agrees modulo 1000003 through 47 at q = 3/5")


def report(q, a):
    result = []
    for x, terms in [(F(1, 2), 192), (F(9, 10), 540)]:
        out = bounds(q, x, a, terms=terms, bits=128)
        result.append(
            {
                "X": str(x),
                "terms": terms,
                "outward_decimal": {
                    k: [decimal(l, 22, False), decimal(r, 22, True)]
                    for k, (l, r) in out.items()
                },
            }
        )
    return {
        "q": str(q),
        "count": len(a) - 1,
        "positive_field": True,
        "bits": 128,
        "quantity": "p and M from real Schur endpoints intersected with geometric bounds",
        "cases": result,
    }


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true")
    p.add_argument(
        "--write", action="store_true", help="update the interval report after replay"
    )
    args = p.parse_args()
    if not __debug__ or (args.quick and args.write):
        p.error("run without -O and use full replay to write the report")
    obj = json.loads(DATA.read_text(encoding="utf-8"))
    q, a = verify(obj)
    if q != F(1, 2) or len(obj["fields"]) != 10:
        raise ArithmeticError("unexpected reference parameters")
    comparison(q, a)
    if not args.quick:
        rebuild(q, obj)
    intervals = report(q, a)
    if args.write:
        REPORT.write_text(
            json.dumps(intervals, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    elif intervals != json.loads(REPORT.read_text(encoding="utf-8")):
        raise ArithmeticError("interval report mismatch")
    print("verified lift and endpoints for q", q, "through order", len(a) - 1)


if __name__ == "__main__":
    main()
