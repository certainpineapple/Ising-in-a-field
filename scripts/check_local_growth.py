"""Compare locally generated coefficients with the two stored transforms."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path
from local_growth import Growth
from local_table import recover, gamma, critical_index
from defect_evolution import Evolution, bounds, change, examples
from intervals import decimal

root = Path(__file__).resolve().parents[1]
report = root / "output" / "checks" / "local_growth.json"


def checked():
    q = Q(1, 2)
    trial = Growth(q)
    f, l = trial.F(7), trial.L(7)
    alt = Evolution(Q(2, 5))
    mag, pair = alt.magnetization(5), alt.L(5)
    table = recover(6)
    # Only now consult the stored coefficients.
    from pressure_correlation import derivatives
    from matching_moments import moments
    from bernstein_law import from_inverse, load_table

    rows = json.loads((root / "data" / "bernstein46.json").read_text(encoding="utf8"))
    if rows[:7] != table or table != from_inverse(load_table()[:7]):
        raise ArithmeticError("local table mismatch")
    for v, n, a, b in [(q, 7, f, l), (Q(2, 5), 5, mag, pair)]:
        ms = moments(v, n)
        _, u0, u1, *_ = derivatives(v, n)
        bond = [r - s for r, s in zip(u0, u1, strict=True)]
        if n == 5:
            ms = change(ms, True)
            bond = change(bond, False)
        if tuple(ms) != a or tuple(bond) != b:
            raise ArithmeticError("comparison of site or bond series")
    err = bounds(Q(99, 100), 12, 9)
    if err[0] >= Q("2.45e-11") or err[1] >= Q("1.23e-11"):
        raise ArithmeticError("iteration bound")
    r = critical_index(46)
    c = gamma(rows[46])[r]
    if not Q("0.99634862") ** 30 < 46 * c**30 < Q("0.99634864") ** 30:
        raise ArithmeticError("scaled critical coordinate")
    return {
        "q=1/2 x series": {
            "F": list(map(str, f)),
            "L": list(map(str, l)),
            "sites_bonds_terms": trial.report(),
        },
        "q=2/5 u series": {
            "M": list(map(str, mag)),
            "L": list(map(str, pair)),
            "sites_bonds_terms": alt.report(),
        },
        "derivatives": examples(),
        "t=99/100 k=12 D=9 exact_integral_errors_upper": [
            decimal(a, 19, True) for a in err
        ],
        "lambda": table,
        "critical_coordinate_46": {"index": r, "gamma": str(c)},
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    data = checked()
    content = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        report.write_text(content, encoding="utf8", newline="\n")
    if report.read_text(encoding="utf8") != content:
        raise ArithmeticError("report differs")
    print(
        "Matched 91 local table entries, two series pairs and",
        data["derivatives"],
        "derivatives.",
    )
