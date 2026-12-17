"""Rebuild the full Bernstein table and finite checks of correlations and tori."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial, isqrt
import json
from pathlib import Path
import bernstein_law as bl
import pressure_correlation as pc
from torus_error import bounds
from intervals import decimal
from pressure_inverse import series_table, load_table

root = Path(__file__).resolve().parents[1]
report = root / "output" / "checks" / "response_laws.json"
dataset = root / "data" / "bernstein46.json"


def constants():
    # sin^2(pi*r/6) uses sqrt(3) at r=1/2,5/2.
    l = F(isqrt(3 * 10**16), 10**8)
    h = l + F(1, 10**8)
    sines = [2588, 5000, 7071, 8660, 9659]
    lower = [(2 - h) / 4, F(1, 4), F(1, 2), F(3, 4), (2 + l) / 4]
    caps = [216, 56, 20, 10, 6]
    vals = []
    for i, t, c in zip(sines, lower, caps, strict=True):
        s = F(i, 10000)
        a = isqrt(10**10 + 100 * i * i)
        b = F(a + int(a * a < 10**10 + 100 * i * i), 100000)
        value = (b - s) ** 6
        if s * s > t or b * b < 1 + s * s or value >= F(c, 1000):
            raise ArithmeticError("frequency bound")
        vals.append(str(value))
    r = F(415, 1000)
    if not (
        (1 + r) ** 2 > 2
        and 2 * r * r / (1 - r**4) < F(1, 2)
        and 2 * r**4 / (1 - r**4) < F(3, 20)
        and F(484, 1000) + 2 * r**7 / (1 - r * r) < F(1, 2)
        and F(132, 1000) + 2 * r**6 / (1 - r * r) < F(3, 20)
    ):
        raise ArithmeticError("frequency sums")
    for x, j, bound in [(F(1, 2), 0, 113), (F(3, 20), 1, 16), (F(3, 20), 0, 102)]:
        n = 5 if j else 6
        s = sum(x**k / factorial(k) for k in range(j, n, 2))
        if s + F(4, 3) * x**n / factorial(n) >= F(bound, 100):
            raise ArithmeticError("hyperbolic bound")
    if 129**2 + 102**2 >= 30000 or sum(F(1, factorial(j)) for j in range(10)) <= F(
        271828, 100000
    ):
        raise ArithmeticError("elementary constants")
    return vals


def show(pair):
    return [decimal(pair[0], 15, False), decimal(pair[1], 15, True)]


def checked():
    rows = bl.from_pressure(series_table())
    if len(rows) != 47 or rows != bl.from_inverse(load_table()):
        raise ArithmeticError("Bernstein rows")
    checks = {}
    for q in [F(1, 10), F(2, 5), F(1, 2), F(9, 10)]:
        A, U0, U1, W0, W1, slack = pc.derivatives(q)
        B, raw = pc.small_torus(q)
        if B != A[:5] or raw[0, 0] != U0[:5] or raw[1, 0] != U1[:5]:
            raise ArithmeticError("displacement cross-check")
        checks[str(q)] = dict(
            positive_counts_W0_W1_slack=[
                sum(v > 0 for v in z) for z in (W0, W1, slack)
            ],
            direct_through_four={
                f"{i},{j}": list(map(str, r)) for (i, j), r in raw.items()
            },
        )
    tori = []
    for q, X in [(F(2, 5), F(1, 4)), (F(4, 5), F(9, 10))]:
        out = bounds(5, q, X)
        t = (1 - X) / (1 + X)
        d = bl.survival(rows, q)
        M, P = bl.intervals(d, t)
        from intervals import ln_bounds

        lo, hi = ln_bounds(1 / (q * q * X))
        p = (lo / 2 + P[0], hi / 2 + P[1])
        for key, interval in [("M", M), ("p", p)]:
            l, h = out[key]
            if max(l, interval[0]) > min(h, interval[1]):
                raise ArithmeticError("disjoint enclosures")
        tori.append(
            dict(
                q=str(q),
                X=str(X),
                L=5,
                torus={k: show(v) for k, v in out.items()},
                bernstein46={"M": show(M), "p": show(p), "p-2K-h": show(P)},
            )
        )
    return rows, dict(
        coordinates=sum(map(len, rows)),
        frequency_upper_bounds=constants(),
        correlations=checks,
        tori=tori,
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    rows, summary = checked()
    table = "[\n" + ",\n".join("  " + json.dumps(r) for r in rows) + "\n]\n"
    for path, s in [
        (dataset, table),
        (report, json.dumps(summary, indent=2, sort_keys=True) + "\n"),
    ]:
        if args.write:
            path.write_text(s, encoding="utf8", newline="\n")
        if path.read_text(encoding="utf8") != s:
            raise ArithmeticError(path.name)
    print(
        "Matched",
        summary["coordinates"],
        "integers, four covariance checks and two pairs of plane enclosures.",
    )
    for d in summary["tori"]:
        print(d["q"], d["X"], d["torus"]["p"], d["bernstein46"]["p"])
