"""Verify retained dimensions, log-pressure coefficients and leading errors."""

from fractions import Fraction as F
from pathlib import Path
from argparse import ArgumentParser
import json
from corner_leading import energy_band, first_missed, pressure, scalar
from corner_series import Series, reference

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / "output/checks/series.json"


def run(t, prime, leading):
    q = F(3, 5)
    engine = Series(q, t, prime, leading)
    coeff, hist = engine.solve()
    end = min(2 * t - 1, 46)
    target = reference(q, end)
    if len(target) != end + 1 or [engine.cast(c) for c in target] != coeff[: end + 1]:
        raise ArithmeticError((t, prime, leading, "reference mismatch"))
    expected_orders = [2 * e for e in range(t) if 2 * e < t for _ in energy_band(e)]
    if sorted(hist[-1]) != expected_orders:
        raise ArithmeticError((t, hist[-1], expected_orders))
    out = {
        "t": t,
        "modulus": prime or None,
        "squared_environment": leading,
        "through": end,
        "calculated_through": len(coeff) - 1,
        "last_orders": list(hist[-1]),
        "max_rank": max(map(len, hist)),
        "coefficients": [str(a) for a in coeff[1:]],
    }
    if leading:
        j = 2 * t
        terms = energy_band(t // 2) if t % 2 == 0 else ()
        Y = q * q
        c = sum(
            ((Y * (1 - Y)) ** (4 * (t // 2)) * Y ** (-8 * b) for _, b in terms), F(0)
        )
        gap = engine.red(engine.cast(reference(q, j)[j]) - coeff[j])
        if engine.cast(j * c) != gap:
            raise ArithmeticError((t, prime, leading, "wrong coefficient at 2t"))
        out.update(omitted=[list(S) for S, _ in terms], log_derivative_deficit=str(gap))
    print(
        "t",
        t,
        "p",
        prime,
        "squared",
        leading,
        "max rank",
        out["max_rank"],
        "checked through",
        end,
        "deficit",
        out.get("log_derivative_deficit"),
        flush=True,
    )
    return out


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument(
        "--write", action="store_true", help="replace the full reference report"
    )
    args.add_argument("--quick", action="store_true", help="run only the short cases")
    opts = args.parse_args()
    if not __debug__ or (opts.quick and opts.write):
        raise SystemExit("Use standard Python, and omit --quick when writing.")
    scalars = []
    for q, r in [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(20, 29), F(21, 29))]:
        ref = pressure(q, 5)
        approx = scalar(q, r)
        if ref[:4] != approx[:4] or ref[4] - approx[4] != first_missed(1, q)[1]:
            raise ArithmeticError((q, "scalar comparison"))
        scalars.append(
            {
                "q": str(q),
                "omega": str(r),
                "pressure_deficit_at_four": str(ref[4] - approx[4]),
            }
        )
    jobs = [(6, 0, False), (1, 0, True), (2, 0, True), (6, 0, True)]
    if not opts.quick:
        jobs += [(24, 1000003, False)]
        jobs += [(t, 0, True) for t in (8, 10, 12)]
        jobs += [(t, 1000003, True) for t in (16, 20, 22)]
    result = {
        "q": "3/5",
        "quantity": "j times the coefficient of x^j in the trial log quotient, starting at j=1",
        "scalar_checks": scalars,
        "cases": [run(*args) for args in jobs],
    }
    if opts.write:
        FILE.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    else:
        saved = json.loads(FILE.read_text(encoding="utf8"))
        if opts.quick:
            saved["cases"] = saved["cases"][: len(jobs)]
        if saved != result:
            raise SystemExit("series report differs")


if __name__ == "__main__":
    main()
