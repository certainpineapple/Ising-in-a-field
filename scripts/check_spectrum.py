"""Validate the degree-46 quadratures and their uniform relative widths."""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
from inverse_bounds import sine_gap_squared
from intervals import decimal, ln_bounds
from positive_spectrum import Spectral, integral

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "spectrum.json"

CASES = [
    ("9/10", "2.226e-38", "1.689e-38"),
    ("4/5", "1.530e-22", "1.075e-22"),
    ("7/10", "9.626e-13", "5.834e-13"),
    ("3/5", "1.199e-5", "4.855e-6"),
    ("1/2", None, "0.55723"),
    ("49/100", None, "1.946"),
    ("47/100", None, "181.29"),
]


def enclose(pair, digits=40):
    a, b = pair
    if a > b:
        raise ArithmeticError("inverted interval")
    return [decimal(a, digits, False), decimal(b, digits, True)]


def describe(S, limit):
    if limit is None:
        if S.b != 1:
            raise ArithmeticError("expected the full interval")
        return dict(support="1", width=None)
    w = S.relative()
    if not 0 < w < F(limit):
        raise ArithmeticError("relative width exceeded")
    return dict(support=str(S.b), width=enclose((w, w), 54), upper=limit)


def report():
    rows = []
    out = {"order": 46, "rows": rows}
    for q0, tree, path in CASES:
        q = F(q0)
        B = Spectral(q, b=1 - sine_gap_squared(q))
        S = Spectral(q)
        single = describe(B, tree)
        improved = describe(S, path)
        if B.b < 1 and not S.relative() < B.relative():
            raise ArithmeticError("sector comparison")
        rows.append(dict(q=q0, degree_only=single, path=improved))
        if q == F(9, 10):
            out["chi_q_0.9"] = enclose(S.solve(1)["chi"], 36)
        if q == F(1, 2):
            y = F(1, 2)
            x = 4 * y * y / (1 + y * y) ** 2
            bounds = S.solve(y, 176)
            for k, w in (("M", "1.77e-28"), ("p", "1.88e-30")):
                if not 0 < bounds[k][1] - bounds[k][0] < F(w):
                    raise ArithmeticError(k)
            out["q_and_y_half"] = {k: enclose(v, 38) for k, v in bounds.items()}
            # Width from integrating magnetization from zero field, before intersection.
            zero = []
            for i, rule in enumerate([S.lo, S.hi]):
                zero.append(
                    (ln_bounds(1 / x, 176)[i] + integral(rule, x, 1, S.b, 176)[i]) / 2
                )
            out["q_and_y_half"]["zero_field_dp"] = enclose(zero, 38)
            out["q_and_y_half"]["zero_field_width_upper"] = decimal(
                zero[1] - zero[0], 16, True
            )
            if not zero[0] <= bounds["dp"][0] <= bounds["dp"][1] <= zero[1]:
                raise ArithmeticError("intersection")
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    obj = report()
    if args.write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    for row in obj["rows"]:
        print(row["q"], row["degree_only"].get("upper", "--"), row["path"]["upper"])
    print(obj["chi_q_0.9"])
    print(obj["q_and_y_half"])
