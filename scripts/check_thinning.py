"""Integer mark sums on the torus and numerical second moments on the plane."""

import json
import math
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

import numpy as np
from plane_kernel import Kernel, TC, serpentine
from random_pins import Pins
from rational_functions import log_interval
from sparse_angle import sources, two_outputs

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "thinning.json"


@lru_cache(maxsize=None)
def log_bounds(x):
    return log_interval(x, 26)


def pin_row(a):
    # 3-by-3 torus, q = exp(-2K) = 1/2. Use weight two on agreeing edges.
    edges = [
        (3 * y + x, 3 * ((y + j) % 3) + (x + i) % 3)
        for y in range(3)
        for x in range(3)
        for i, j in ((1, 0), (0, 1))
    ]
    weights = [
        2 ** sum(((s >> x) ^ (s >> y)) & 1 == 0 for x, y in edges) for s in range(512)
    ]
    num, den = a.numerator, a.denominator
    v = F(1, 3)
    prob = v / a
    norm = sum(weights)
    tally = Counter()
    for marks in range(512):
        k = marks.bit_count()
        factor = [(den - num) ** j * (den + num) ** (k - j) for j in range(k + 1)]
        z = m = 0
        for spin, weight in enumerate(weights):
            amount = weight * factor[(marks & spin).bit_count()]
            z += amount
            m += (9 - 2 * spin.bit_count()) * amount
        tally[(k, F(z, norm * den**k), F(m, 9 * z))] += 1
    mass = quenched = numerator = denominator = 0
    lo = hi = 0
    for (k, z, m), count in tally.items():
        p = count * prob**k * (1 - prob) ** (9 - k)
        mass += p
        quenched += p * m
        numerator += p * m * z
        denominator += p * z
        l, h = log_bounds(z)
        lo += p * l / 9
        hi += p * h / 9
    assert mass == 1
    ann = numerator / denominator
    assert ann / (1 + (a - v) * ann) <= quenched <= ann
    a_lo, a_hi = (x / 9 for x in log_bounds(denominator))
    if a > v:
        assert hi < a_lo and a_hi - lo < v * (a - v) * ann / 2
    else:
        assert a_lo == lo and a_hi == hi
    numerical = Pins(3, 3, math.log(2) / 2).report(float(v), float(a))
    for key, val in dict(F=lo, M=quenched, ann_M=ann, ann_F=a_lo).items():
        assert abs(numerical[key] - float(val)) < 1e-13

    def endpoints(l, h):
        return [(10**18 * l) // 1, -((-(10**18) * h) // 1)]

    return dict(
        strength=str(a),
        groups=len(tally),
        mean_Z=str(denominator),
        magnetization=str(quenched),
        weighted_magnetization=str(ann),
        F_times_10_18=endpoints(lo, hi),
        log_mean_Z_per_site_times_10_18=endpoints(a_lo, a_hi),
    )


def sparse():
    sites = [x for x in serpentine(1) if x != (0, 0)]
    coeff = sources(Kernel(TC, 128), sites)
    rows = []
    for v in (1 / 3, 0.08):
        for t in (1.0, 0.5, v, v / 2):
            mass, mean, a, b = two_outputs(coeff, v, t)
            np.testing.assert_allclose(mass, mean, rtol=1e-12, atol=0)
            np.testing.assert_allclose(a, b, rtol=1e-12, atol=0)
            rows.append(
                dict(
                    v=v,
                    t=t,
                    ratio=mass[1] / mass[0],
                    DD=a[0, 0],
                    YY=a[1, 1],
                    DY=a[0, 1],
                )
            )
    return rows


def main():
    pins = [pin_row(F(j, 3)) for j in (1, 2, 3)]
    for key in ("mean_Z", "weighted_magnetization", "log_mean_Z_per_site_times_10_18"):
        assert len({str(x[key]) for x in pins}) == 1
    data = dict(torus=pins, numerical_plane=sparse())
    if "--write" in sys.argv:
        REPORT.write_text(
            json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    saved = json.loads(REPORT.read_text(encoding="utf8"))
    assert data.keys() == saved.keys()
    assert pins == saved["torus"]
    for row, ref in zip(data["numerical_plane"], saved["numerical_plane"], strict=True):
        assert row.keys() == ref.keys()
        for key, x in row.items():
            assert abs(x - ref[key]) < 1e-11
    print("Three rational torus rows and eight numerical plane moment matrices matched")


if __name__ == "__main__":
    main()
