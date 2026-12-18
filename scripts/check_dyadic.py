"""Rebuild and verify the 100 pressure enclosures for the two dyadic tests."""

from fractions import Fraction as F
import json
from pathlib import Path
import sys

from dyadic_witness import activity, dual_residual, residual, spin_sum
from rational_functions import log_interval
from strip_bounds import decimal_end

FILE = Path(__file__).resolve().parents[1] / "output/checks/dyadic.json"


def box(l, h, digits):
    return [str(decimal_end(l, False, digits)), str(decimal_end(h, True, digits))]


def certificate(dual):
    s, r = F(2, 5), F(3, 5)
    mult = 2 if dual else 1
    log_l, log_h = log_interval(r / s, terms=48)
    l, h = -mult * log_h, -mult * log_l
    entries = []
    for j in range(-20, 5):
        ts, tr = s * F(2) ** j, r * F(2) ** j

        def point(t):
            return dual_residual(t, 9, 62) if dual else residual(t, F(1), 9, 62)

        a, b = point(ts)
        c, d = point(tr)
        assert a <= b and c <= d
        entries.append({"j": j, "left": box(a, b, 25), "right": box(c, d, 25)})
        l += a - d
        h += b - c
    hot = 3 * (r - s) * F(2) ** (-20)
    cold = mult * activity(32 * s)[1]
    full = h + hot + cold
    if dual:
        assert F("-.00122828") < l <= full < F("-.00122698")
    else:
        assert F(".00096374") < l <= full < F(".00096516")
        assert 2 * l > F(".00192748")
    return {
        "rows": entries,
        "partial": box(l, h, 18),
        "hot_upper": str(hot),
        "cold_upper": str(cold),
        "defect": box(l, full, 18),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    s_l, s_h = spin_sum(F(5, 4))
    r_l, r_h = spin_sum(F(7, 4))
    d, e = 2 * (s_l - r_h), 2 * (s_h - r_l)
    assert F(".000165") < d <= e < F(".000166")
    assert 8 * log_interval(F(2))[1] < 6 * F(31, 32) ** 2
    tables = {
        "width": 9,
        "bits": 62,
        "minus_derivative": box(d, e, 18),
        "spin": certificate(False),
        "edge": certificate(True),
    }
    if "--write" in sys.argv:
        FILE.write_text(
            json.dumps(tables, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    assert json.loads(FILE.read_text(encoding="utf8")) == tables
    print("negative derivative", tables["minus_derivative"])
    for key in ("spin", "edge"):
        p = tables[key]
        print(key, p["partial"], p["hot_upper"], p["cold_upper"], p["defect"])


if __name__ == "__main__":
    main()
