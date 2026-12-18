from fractions import Fraction as F
from paired_thermal import box, crosscheck
from two_temperatures import physical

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

def table_check():
    from paired_thermal import hot, rows, cold
    from two_temperatures import data, recover

    n = 17
    g, field, h = data(n)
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

if __name__ == "__main__":
    table_check()
    paired_widths()
