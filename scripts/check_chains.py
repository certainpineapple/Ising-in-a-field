"""Check both low-temperature certificates, real-field minors and the log-moment test."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json

from intervals import decimal
from chain_density import low_bound, negative, recover
from chain_exclusion import exclusion, shifted, proof
from chain_log import certify, majorant, nodes
from contour_tail import bounds, area_counts, CUTOFF, finite, coarse, search
from contour_square import verify
from pressure_inverse import series_table, load_table
from inverse_generate import generate

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "chains.json"


def digest(values):
    return sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


def interval(x, places=22):
    return [decimal(x, places, False), decimal(x, places, True)]


def slope_data(a, u):
    return dict(
        finite_lower=decimal(a, 20, False),
        tail_upper=decimal(u, 20, True),
        lower_minus_gprime_over_q4=decimal(2 * (a - u), 20, False),
    )


def small(radii):
    B = generate(13)
    a = recover(B)
    q = F(1, 5)
    T = F(103, 100)
    c = area_counts(CUTOFF)
    if radii is None:
        radii = search(c, q, T, 14)
    u = finite(c, q, T, radii, 14)[-1] + coarse(q, F(51, 50), F(73, 100))[-1]
    b = low_bound(13, table=a, limit=25)
    k, d = negative(table=B)
    if (
        not b > F("0.4993")
        or not u / q**4 < F("0.1262")
        or k != 6
        or d >= 0
        or proof(7, B)[1] >= F(3, 4)
    ):
        raise ArithmeticError("small reconstruction")
    if a != series_table()[:14] or B != load_table()[:14]:
        raise ArithmeticError("rectangle reconstruction mismatch")
    return {"radii": radii, **slope_data(b, u / q**4)}


def report(radii):
    b = low_bound()
    t = 256 * bounds()[F(1, 4)][-1]
    if not (b > F("0.29258") and t < F("0.1916") and 2 * (b - t) > F("0.2")):
        raise ArithmeticError("order 46")
    a, c, d, e = verify()
    if a != series_table()[:37] or 2 * (c - d - e) <= F("0.28"):
        raise ArithmeticError("order 36")
    obj = {
        "q_le_quarter": {
            "46": slope_data(b, t),
            "36": dict(
                short_upper=decimal(d, 20, True),
                long_upper=decimal(e, 20, True),
                **slope_data(c, d + e),
            ),
        },
        "q_le_fifth": {"13": small(radii)},
    }
    k, v = negative()
    if k != 6 or not F("-1.717e-29") < v < F("-1.716e-29"):
        raise ArithmeticError("sixth minor")
    obj["det6_at_q_0.9"] = str(v)
    obj["minors"] = []
    for r, h in [(7, F(0)), (16, F(0)), (24, F(3, 2))]:
        p = exclusion(r)
        lo, hi = proof(r, polynomial=p)
        w = shifted(p, h)
        obj["minors"].append(
            dict(
                size=r,
                shift=str(h),
                degree=len(p) - 1,
                negative=sum(v < 0 for v in w),
                positive=sum(v > 0 for v in w),
                primitive_sha256=digest(p),
                q=interval(lo, 14)[:1] + interval(hi, 14)[1:],
            )
        )
    g, s, n = certify()
    if len(nodes) != 23 or g <= F("5.33e-9") or s <= F("9.36e-5") or n != 64:
        raise ArithmeticError("log-moment inequality")
    P = majorant()
    obj["log_test"] = dict(
        nodes_over_10_to_10=nodes,
        coefficients=list(map(str, P)),
        left_gap_lower=decimal(g, 21, False),
        derivative_gap_lower=decimal(s, 21, False),
        intervals=n,
    )
    return obj


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    radii = (
        None
        if args.write
        else json.loads(REPORT.read_text(encoding="utf8"))["q_le_fifth"]["13"]["radii"]
    )
    obj = report(radii)
    if args.write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    print("q <= 1/4", obj["q_le_quarter"])
    print("q <= 1/5", obj["q_le_fifth"]["13"]["lower_minus_gprime_over_q4"])
    print(
        "minors",
        [(v["size"], v["degree"], v["negative"], v["q"]) for v in obj["minors"]],
    )
    print(
        "log test",
        *[
            obj["log_test"][key]
            for key in ("left_gap_lower", "derivative_gap_lower", "intervals")
        ],
    )
