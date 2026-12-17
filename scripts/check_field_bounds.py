"""Check field bounds against order-46 tables, exact quadratures and printed cutoffs."""

import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from bernstein_law import survival, intervals, from_pressure
from pressure_inverse import series_table
from intervals import decimal, ln_bounds
from critical_fold import run
from eval_local import calculate, qX, atom_lower
from spectral_region import sharp
from matching_moments import moments
from positive_spectrum import rule, value

OUT = Path(__file__).resolve().parents[1] / "output/checks/field_bounds.json"


def box(v, places):
    return [decimal(a, places, i == 1) for i, a in enumerate(v)]


def local_check():
    table = from_pressure(series_table()[:47])
    out = []
    for q, X in [
        (Q(1, 2), Q(1, 64)),
        (Q(1, 5), Q(1, 8)),
        (Q(7, 10), Q(1, 4)),
        (Q(2, 5), Q(1, 2)),
        (Q(4, 5), Q(1, 3)),
    ]:
        t = (1 - X) / (1 + X)
        x = 1 - t * t
        d = survival(table, q)
        data = qX(q, X, 5)
        if list(calculate(q, X, 5, 88)[2]) != d[:6]:
            raise ArithmeticError("local coefficients")
        atom = atom_lower(q, 180)
        M, r = intervals(d, t, atom)
        lo, hi = ln_bounds(q * q * X, 200)
        p = (r[0] - hi / 2, r[1] - lo / 2)

        def beta(j):
            return Q(comb(2 * j, j), 4**j)

        chi = sum(2 * j * beta(j) * x**j * (d[j - 1] - d[j]) for j in range(1, 47))
        if 95 * x > 94:
            raise ArithmeticError("tail not decreasing")
        c = (chi, chi + 94 * beta(47) * x**47 * (d[46] - atom))
        row = dict(q=str(q), X=str(X))
        for key, (l, h) in [("p", p), ("M", M), ("chi", c)]:
            u, v = data[key]
            if not u <= l <= h <= v:
                raise ArithmeticError((q, X, key))
            row[key] = {"order_5": box((u, v), 18), "order_46": box((l, h), 18)}
        out.append(row)
    return out


def joint():
    rows = []
    for q, t in [(Q(1, 2), Q(1, 11)), (Q(1, 4), Q(2, 3)), (Q(2, 5), Q(1, 3))]:
        a = moments(q, 46)
        d = [c * 4**j / comb(2 * j, j) for j, c in enumerate(a)]
        orders = [1, 2, 3, 4, 5, 6, 12, 20, 46]
        for n in orders:
            (l, h), bounds, _, _ = sharp(d[: n + 1], t)
            if (l, h) != tuple(
                value(rule(a[: n + 1], Q(1), v), 1 - t * t) for v in (False, True)
            ):
                raise ArithmeticError((q, t, n))
        rows.append(
            dict(
                q=str(q),
                t=str(t),
                orders=orders,
                M=box((t * l, t * h), 15),
                chi=box(bounds, 15),
            )
        )
    return rows


def critical():
    rows = []
    bounds = {
        Q(9, 10): ("0.00218889", "0.00030137"),
        Q(4, 5): ("0.00080750", "0.000001177"),
        Q(3, 4): ("0.00042455", "0.00000005634"),
        Q(1, 2): ("0.0000013719", "3e-16"),
    }
    for X, (data, j, w) in run(verbose=False).items():
        width = data["p"][1] - data["p"][0]
        if not (j == 12034 and w > Q(bounds[X][0]) and 0 < width < Q(bounds[X][1])):
            raise ArithmeticError(("critical width", X))
        if X == Q(4, 5):
            for key, l, h in [
                ("p", "1.02481999286", "1.02482116913"),
                ("M", "0.90486104462", "0.90496194564"),
                ("chi", "0.45808959649", "0.46847204433"),
            ]:
                if not Q(l) < data[key][0] <= data[key][1] < Q(h):
                    raise ArithmeticError((X, key))
        rows.append(
            dict(
                X=str(X),
                j=j,
                majority_width_lower=decimal(w, 20, False),
                polynomial_width_upper=decimal(width, 20, True),
                **{k: box(v, 20) for k, v in data.items()},
            )
        )
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    checks = dict(local=local_check(), joint=joint(), critical=critical())
    result = json.dumps(checks, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.parent.mkdir(exist_ok=True, parents=True)
        OUT.write_text(result, encoding="utf8", newline="\n")
    if OUT.read_text(encoding="utf8") != result:
        raise ArithmeticError("field report changed")
    print("5 local comparisons, 27 quadrature pairs, 4 critical width comparisons")


if __name__ == "__main__":
    main()
