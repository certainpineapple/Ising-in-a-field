"""Exact local brackets, success intervals and sizes without expanding large graphs."""

import json
import sys
from fractions import Fraction as F
from pathlib import Path

from evaluate_local import compute
from finite_code import FairBits, RationalBuilder
from rational_functions import log_interval
from strip_bounds import decimal_end

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "local_code.json"


def example():
    b = RationalBuilder({(0, 0), (1, 0)}, F(2, 3), F(27, 56), cap=lambda *_: 1)
    out = b.sample()
    bits = FairBits(b.probabilities)
    pair = [bits.graph(f) for f in (out.ok, out.negative[0, 0])]
    s, j = (g.angular_fraction() for g in pair)
    assert j / s == F(17, 178)
    return dict(
        axes=bits.count,
        valid=str(bits.valid_mass),
        columns=[len(g.edges) + 1 for g in pair],
        success=str(s),
        joint=str(j),
        ratio=str(j / s),
    )


def row(radius, future, previous):
    q = x = F(1, 2)
    first, last = (True, False) if future else (False, True)
    bounds = []
    values = []
    data = {}
    for upper, wired in enumerate((first, last)):
        s, j, n, v = compute(radius, future, q, x, wired)
        assert F(7, 8) <= s[0] <= s[1] <= 1
        assert j[0] / s[0] == j[1] / s[1]
        a = j[0] / s[0]
        assert x * q**4 / (1 + x * q**4) <= a <= F(1, 2)
        data["plus" if wired else "free"] = dict(
            coins=n, success=list(map(str, s)), joint=list(map(str, j)), negative=str(a)
        )
        values.append(v)
        target = log_interval(v)[upper] / 2 if future else v
        bounds.append(str(decimal_end(target, bool(upper), 16)))
    assert values[0] <= values[1]
    if previous:
        assert previous[0] <= values[0] and values[1] <= previous[1]
    assert F(bounds[1]) - F(bounds[0]) <= (2 * q * q if future else 4) * x ** (
        radius + 1
    )
    return dict(
        radius=radius, observable="p" if future else "M", bracket=bounds, **data
    ), values


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = {"q": "1/2", "X": "1/2", "pair": example(), "rows": []}
    for future in (True, False):
        previous = None
        for radius in range(7):
            record, previous = row(radius, future, previous)
            data["rows"].append(record)
        print(record["observable"], record["bracket"], record["plus"]["coins"])
    if "--write" in sys.argv:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    assert json.loads(REPORT.read_text(encoding="utf8")) == data
    print("14 nested brackets and 28 block calculations matched")


if __name__ == "__main__":
    main()
