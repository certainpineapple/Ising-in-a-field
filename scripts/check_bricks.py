"""Compare all grouped and ungrouped coefficients on a torus and two plane enclosures."""

from fractions import Fraction as F
from math import exp, log
import json
from pathlib import Path
import sys

from brick_series import parameters
from junction_series import evaluate, local_table, radii
from junction_certificate import enclosure
from strip_bounds import bounds, decimal_end, half_log, magnetization
from test_junction_series import sum_sectors

REPORT = Path(__file__).resolve().parents[1] / "output/checks/bricks.json"


def torus():
    # The periods (4,0), (4,4) generate 4 Z^2. These rows are in physical coordinates.
    split = [[0, 0] for _ in range(9)]
    paired = [[0, 0] for _ in range(5)]
    for bits in range(1 << 16):

        def down(x, y):
            return (bits >> ((x % 4) + 4 * (y % 4))) & 1

        cuts = sum(
            (down(x, y) ^ down(x + 1, y)) + (down(x, y) ^ down(x, y + 1))
            for y in range(4)
            for x in range(4)
        )
        centers = [down(2 * (y // 2), y) + down(2 * (y // 2) - 1, y) for y in range(4)]
        weight = 1 << (48 - cuts - bits.bit_count())
        for row in (split[sum(centers)], paired[sum(c > 0 for c in centers)]):
            row[0] += weight
            row[1] += (16 - 2 * bits.bit_count()) * weight
    W, m0, norm = local_table(F(1, 2), F(1, 2))
    for grouped, rows in enumerate((split, paired)):
        sectors = sum_sectors(1, 2, len(rows) - 1, norm, bool(grouped), True)
        scale = W**2 * 2**48
        assert rows == [[scale * f, scale * (16 * m0 * f + t)] for f, t in sectors]
    return dict(q="1/2", z="1/2", scale=2**48, site=split, pair=paired)


def endpoints(ab):
    return [str(decimal_end(x, bool(i), 18)) for i, x in enumerate(ab)]


def intervals():
    q = F(1, 16)
    for z, n in ((F(1, 4), 4), (F(1, 16), 3)):
        p, m = enclosure(q, z, n, limit=n + 1)
        (a, _), (_, b) = bounds(6, q, z, bits=90)
        ps = F(half_log(a, False, 22)), F(half_log(b, True, 22))
        ms = magnetization(6, q, z, pairs=4, bits=90)
        for outer, inner in ((p, ps), (m, ms)):
            assert outer[0] <= inner[0] <= inner[1] <= outer[1]
        yield dict(
            q=str(q),
            z=str(z),
            degree=n,
            radius=str(radii(q, z)[1]),
            pressure=endpoints(p),
            magnetization=endpoints(m),
            strip_pressure=endpoints(ps),
            strip_magnetization=endpoints(ms),
        )


def examples():
    for K, H in ((log(2) / 2, log(2) / 2), (1, 0.4), (1.4, 0.8)):
        q, x, c, d, e, u = parameters(K, H)
        z = exp(-2 * H)
        A, D = radii(q, z)
        row = dict(K=K, H=H, z=z, x=x, c0=c, c1=d, c2=e, edge=u, site=A, pair=D)
        if D < 1:
            p, m, dp, dm = evaluate(K, H, 3, grouped=True, limit=4)
            row.update(p3=p, M3=m, pressure_tail=dp, magnetization_tail=dm)
        yield row


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: check_bricks.py [--write]")
    data = dict(
        torus=torus(), intervals=list(intervals()), numerical_only=list(examples())
    )
    if sys.argv[1:]:
        REPORT.write_text(
            json.dumps(data, sort_keys=True, indent=2) + "\n",
            encoding="utf8",
            newline="\n",
        )
    stored = json.loads(REPORT.read_text(encoding="utf8"))
    for name in ("torus", "intervals"):
        assert stored[name] == data[name]
    for a, b in zip(stored["numerical_only"], data["numerical_only"], strict=True):
        assert a.keys() == b.keys()
        assert all(abs(a[k] - b[k]) < 1e-12 for k in a)
    print(data)
