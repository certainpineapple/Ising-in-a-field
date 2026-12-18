"""Strict rational comparisons for the endpoint and strip tables."""

from decimal import Decimal
from fractions import Fraction as F
from paired_thermal import box, crosscheck
from strip_bounds import bounds, half_log, magnetization
from temperature_bounds import exp_bounds, grid
from two_temperatures import evaluate, parameter, physical


def table_check():
    from paired_thermal import hot, rows, cold
    from two_temperatures import data, recover

    n = 20
    g, field, h = data(n)
    assert len(g) == 625
    assert recover({(a, d): v for (a, d), v in g.items() if d <= a}, n) == (field, h)
    assert {key: v for key, v in g.items() if key[1] <= 17} == cold(17)
    reference = rows("pressure46.json")
    assert h == hot(n)
    positions = 0
    for a in range(1, n + 1):
        assert [a * f for f in field[a]] == reference[a]
        positions += len(field[a])
    print(
        "packed terms, independent activity positions, hot entries",
        len(g),
        positions,
        len(h),
        flush=True,
    )


def paired_widths():
    crosscheck()
    # Limits apply to the computed outer intervals, after allowing for rounding.
    w = F(4, 5)
    limits = (
        (
            F(1, 3),
            F(323, 400),
            ("7.75e-8", "6.87e-8"),
            ("6.02e-14", "5.56e-14"),
            ("1.28e-23", "1.23e-23"),
        ),
        (
            F(-1, 2),
            F(9, 100),
            ("1.17e-4", "5.16e-4"),
            ("3.49e-5", "1.60e-4"),
            ("4.55e-8", "2.32e-7"),
        ),
    )
    for b, Y, *pairs in limits:
        assert physical(b, w)[0] == Y
        for (m, n), (dp, dm) in zip(((10, 10), (10, 20), (17, 34)), pairs, strict=True):
            (l, u), (c, d), factor = box(b, w, m, n)
            assert 0 < factor < 1
            assert 0 <= u - l < F(dp) and 0 <= d - c < F(dm), (
                b,
                m,
                n,
                float(u - l),
                float(d - c),
            )
            print("widths below", b, m, n, dp, dm, flush=True)


def strip_check():
    for q, w, n in (
        (F(1, 17), F(11, 17), 9),
        (F(9, 20), F(1, 4), 9),
        (F(5, 6), F(8, 27), 9),
        (F(2, 5), F(3, 5), 10),
    ):
        b = parameter(q * q, w)
        cache = {}
        (l, _), (_, u) = bounds(n, q, w * w, bits=135, cache=cache)
        c, d = magnetization(
            n, q, w * w, pairs=7, ratio=F(257, 256), bits=135, cache=cache
        )
        (pl, pu), (ml, mu) = evaluate(b, w, 10)
        assert pl < F(half_log(l, False, 40)) <= F(half_log(u, True, 40)) < pu
        assert ml < c <= d < mu, (q, w, float(ml), float(c), float(d), float(mu))
        print("strip inside Taylor", q, w, n, flush=True)

    # q, X each increase as their corresponding physical parameters decrease.
    def bracket(x):
        lo, hi = exp_bounds(Decimal(x), 50)
        return grid(lo, 30, False), grid(hi, 30, True)

    q, Q = bracket("-0.88")
    x, X = bracket("-0.02")
    (l, _), _ = bounds(12, Q, X)
    _, (_, u) = bounds(12, q, x)
    left, right = half_log(l, False), half_log(u, True)
    assert Decimal("0.93590759") < left <= right < Decimal("0.93621370"), (left, right)
    print("weak pressure", left, right)


if __name__ == "__main__":
    table_check()
    paired_widths()
    strip_check()
