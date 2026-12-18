"""Rational series and response checks with separate numerical Bethe comparisons."""

import json
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import mpmath as mp

from plaquette import direct_test, prediction
from pressure_comparison import predictions, examples
from strip_bounds import bounds, half_log
from test_pressure_comparison import loop_counts
from test_two_copies import torus_data

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "four_spin.json"


def paths():
    # a=exp(s), b=exp(M). A single edge has determinant a**2-a**(-2).
    rows = []
    for a, b in ((Q(3, 2), Q(4, 1)), (Q(7, 5), Q(7, 3)), (Q(11, 10), Q(5, 2))):
        largest = (a * (b**2 + b ** (-2)) + a + a ** (-3)) ** 2
        vals = []
        for p, r in product((b, 1 / b, Q(1)), repeat=2):

            def entry(i, j):
                return sum(
                    a ** (i * x + x * y + y * j) * p**x * r**y
                    for x, y in product((-1, 1), repeat=2)
                )

            off = entry(1, -1) * entry(-1, 1)
            assert entry(1, 1) * entry(-1, -1) - off == (a**2 - a ** (-2)) ** 3
            assert off <= largest
            if p == r == b:
                assert off == largest
            if p == b and r == 1 / b:
                assert largest - off == (a**2 - a ** (-2)) * (b**2 - b ** (-2)) ** 2
            vals.append(str(off))
        rows.append(dict(exp_s=str(a), exp_M=str(b), products=vals))
    return rows


def series():
    rows = []
    for side, kind in ((6, "square"), (7, "hole")):
        for var, fixed in product(("w", "z"), (Q(1, 2), Q(3, 5))):
            vals = direct_test(side, kind, var, fixed)
            theory = prediction(kind, var, fixed)
            for key, jet in vals.items():
                n, x = jet.leading()
                assert (n, x) == theory[key]
                last = 10 if var == "z" and key == "bond" else 11
                rows.append(
                    dict(
                        side=side,
                        geometry=kind,
                        variable=var,
                        fixed=str(fixed),
                        observable=key,
                        first=n,
                        leading=str(x),
                        coefficients=list(map(str, jet.a[: last + 1])),
                    )
                )
    return rows


def rates():
    rows = []
    for q, z in (
        (Q(1, 2), Q(1, 2)),
        (Q(2, 5), Q(49, 50)),
        (Q(4, 5), Q(1, 16)),
        (Q(1, 9), Q(1, 40)),
    ):
        m, c, u, du = torus_data(4, q, z)
        t = (1 - q) / (1 + q)
        rate = m * (4 + 12 * t * (1 - c) / (1 - t * c))
        assert 4 * m < rate < -du / u
        rows.append(
            {
                k: str(v)
                for k, v in dict(
                    q=q,
                    X=z,
                    m=m,
                    c=c,
                    U=u,
                    dU=du,
                    base=4 * m,
                    bound=rate,
                    observed=-du / u,
                ).items()
            }
        )
        print(q, z, *(f"{float(x):.6f}" for x in (4 * m, rate, -du / u)))
    return rows


def comparison():
    rows = []
    for q, z in examples:
        low, high = bounds(7, q, z)
        with mp.workdps(42):
            vals = predictions(q, z)
            row = {k: mp.nstr(v, 15) for k, v in vals.items()}
        with mp.workdps(65):
            other = predictions(q, z)
            assert all(
                abs(mp.mpf(row[k]) / v - 1) < mp.mpf("6e-15") for k, v in other.items()
            )
        rows.append(
            dict(
                q=str(q),
                X=str(z),
                approximate=row,
                strip_lower=str(half_log(low[0], False, 16)),
                strip_upper=str(half_log(high[1], True, 16)),
            )
        )
    return rows


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = dict(
        series=series(),
        torus4=rates(),
        detours=paths(),
        loop_histogram=[[*k, v] for k, v in sorted(loop_counts().items())],
        comparisons=comparison(),
    )
    if "--write" in sys.argv:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    saved = json.loads(REPORT.read_text(encoding="utf8"))
    for a, b in zip(data["comparisons"], saved["comparisons"], strict=True):
        current, archived = a.pop("approximate"), b.pop("approximate")
        assert current.keys() == archived.keys()
        with mp.workdps(42):
            for key, v in current.items():
                assert abs(mp.mpf(archived[key]) / mp.mpf(v) - 1) < mp.mpf("1e-13")
    assert data == saved
    print(
        len(data["series"]),
        "series, 4 rates, 27 path products, a loop histogram and 6 comparison rows matched",
    )


if __name__ == "__main__":
    main()
