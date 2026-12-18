"""Finite, exact checks for the diagonal pressure detector and Hankel estimates."""

from math import lcm
from fractions import Fraction as F

from pressure_detector import (
    ROOT,
    RAW,
    I,
    det,
    read,
    residual,
    series_inputs,
    weights,
    deviations,
)


def conv(a, b, t):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(t + 1)]


def determinant_terms(rows, l, k):
    """Strip x^(l+i+j) from each entry before the division-free determinant."""
    t = (k - 1) * (l + k - 2)
    N = l + 2 * k - 2 + t
    if len(rows) < 2 * k - 1 or len(rows[0]) <= N:
        raise ValueError("degree")
    data = []
    for j in range(2 * k - 1):
        assert not any(rows[j][: l + j])
        data.append(rows[j][l + j : l + j + t + 1])
    D = {0: [1] + [0] * t}
    for i in range(k):
        B = {}
        for mask, co in D.items():
            for j in range(k):
                bit = 1 << j
                if mask & bit:
                    continue
                key = mask | bit
                r = conv(co, data[i + j], t)
                sig = (-1) ** ((mask >> j).bit_count())
                b = B.setdefault(key, [0] * (t + 1))
                for n, a in enumerate(r):
                    b[n] += sig * a
        D = B
    row = D[(1 << k) - 1]
    if any(row[:-1]):
        raise ArithmeticError("an earlier term survived")
    return k * (l + k - 1) + t, row[-1]


def verify_first(l, b, m, Y, source=RAW):
    L = l + 2 * b - 2
    t = (b - 1) * (l + b - 2)
    N = L + t
    if 2 * m + 2 - L < 2 * L - 1:
        raise ValueError("narrow window")
    q, rows = series_inputs(l, L, m, Y, N, source)
    plane = read(ROOT / "pressure46.json")["rows"]
    A = Y.numerator
    B = Y.denominator
    M = lcm(*range(1, N + 1))
    for n in range(1, N + 1):
        p = sum(c * A**i * B ** (2 * n - i) for i, c in enumerate(plane[n]) if c)
        for row in rows:
            row[n] = (row[n] - q * p) * (M // n)
    diff = [
        [a - 2 * c + e for a, c, e in zip(rows[j], rows[j + 1], rows[j + 2])]
        for j in range(2 * b - 3)
    ]
    d = (3 - 5 * Y) / (3 - Y)
    v = residual(d, L)
    for k, tab in ((b, rows), (b - 1, diff)):
        degree, val = determinant_terms(tab, l, k)
        target = det([[v[l + i + j] for j in range(k - 1)] for i in range(k - 1)])
        assert val == M**k * (2 * A * (B - A)) ** degree * target, (l, b, m, Y, k)
    return N


def truncated_D(l, X, source=RAW, N=41):
    """Y-polynomials of the three differences, with individual Lee-Yang tails."""
    m = (5 * l + 2) // 3 + 5
    L = l + 4
    q = L * (2 * m + 1 - L)
    tab = read(source)
    if not (l >= 1 and 0 < X < 1 and m <= tab["m"] and N <= tab["D"]):
        raise ValueError("arguments")
    M = lcm(*range(1, N + 1))
    B = X.denominator
    scale = M * B**N
    factors = [0] + [X.numerator**i * B ** (N - i) * (M // i) for i in range(1, N + 1)]
    cols = {}

    def col(a, b):
        a, b = sorted((abs(a), abs(b)), reverse=True)
        if (a, b) not in cols:
            v = [0] * (2 * N + 1)
            data = tab["coeff"][f"{a},{b}"]
            for n in range(1, N + 1):
                for i, c in enumerate(data[n]):
                    v[i] += factors[n] * c
            cols[a, b] = v
        return cols[a, b]

    rows = []
    for j in range(l, l + 4):
        v = [a * (q - j * (2 * m + 1 - j)) for a in col(m, m)]
        for h in range(j - m, m + 1):
            for i, c in enumerate(col(j - h, h)):
                v[i] += j * c
        rows.append(v)
    D = [[a - b for a, b in zip(v, w)] for v, w in zip(rows, rows[1:])]
    tail = 2 * q * X ** (N + 1) / ((1 - X) * (N + 1))
    return D, scale, tail


def evaluate_D(table, Y):
    D, scale, tail = table
    cols = []
    for row in D:
        if isinstance(Y, I):
            v = I(0)
            for c in reversed(row):
                v = (v * Y + c).round(270)
        else:
            v = 0
            t = 1
            for c in reversed(row):
                v = v * Y.numerator + c * t
                t *= Y.denominator
            v = I(F(v, Y.denominator ** (len(row) - 1)))
        cols.append((v / scale + I(-tail, tail)).round(260))
    a, b, c = cols
    r = b / a
    return (a * c - b * b) / (a * b * b * (I(1) - r * r))


def certified_root(l, k, X, lo, hi, bits=43, source=RAW, N=41):
    """Prove existence by sign change and nonzero denominators, not uniqueness."""
    tables = [truncated_D(l + i, X, source, N) for i in range(k + 1)]
    w = weights(l, k) if k else [1]

    def value(y):
        return sum((evaluate_D(t, y) - F(1, 4)) * a for t, a in zip(tables, w))

    assert value(lo).l > 0 and value(hi).h < 0
    for _ in range(bits):
        x = (hi + lo) / 2
        z = value(x)
        if z.h < 0:
            hi = x
        elif z.l > 0:
            lo = x
        else:
            break
    assert value(lo).l > 0 and value(hi).h < 0
    value(I(lo, hi))  # Denominators certified on the complete interval.
    return I(lo, hi)


if __name__ == "__main__":
    from period_inputs import SHORT

    source = SHORT
    for l, k in (
        (1, 0),
        (2, 0),
        (3, 0),
        (4, 0),
        (1, 1),
        (2, 1),
        (3, 1),
        (1, 2),
        (2, 2),
        (1, 3),
    ):
        root = certified_root(
            l,
            k,
            F(1, 64),
            F(1, 4),
            F(2, 3),
            source=source if l + k > 3 else RAW,
            N=27 if l + k > 3 else 41,
        )
        print("l", l, "k", k, "finite root", root.text(13))
    for Y in (F(1, 4), F(1, 2), F(3, 5), F(2, 3), F(9, 10)):
        for b in range(2, 6):
            verify_first(1, b, 12, Y, source)
        print("Y", Y, "series checks for ranks 2 to 5 passed")
        for b, v in enumerate(deviations(1, 5, 12, Y, F(1, 64), source, 27), 2):
            assert v.l * v.h > 0
            print(b, "error", v.text(54))
