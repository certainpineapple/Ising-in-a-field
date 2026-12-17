"""A necessary inequality for the chain measure from its imaginary-field log moment."""

from fractions import Fraction as F
from math import comb
from pressure_inverse import add, times, evalpoly, series_table
from intervals import ln_bounds
from inverse_zero import log_integral_factor

nodes = [
    62122513,
    189883687,
    395799512,
    678980001,
    1036629337,
    1464420112,
    1957098257,
    2505162217,
    3096114758,
    3720022281,
    4367000660,
    5025524351,
    5684015767,
    6330773198,
    6954043677,
    7542360625,
    8084861320,
    8571552043,
    8993475959,
    9342825115,
    9613008986,
    9798586034,
    9894205584,
]


def derivative(p):
    return [i * c for i, c in enumerate(p) if i]


def majorant(nums=nodes, den=10**10):
    if sorted(set(nums)) != nums or not 0 < nums[0] <= nums[-1] < den:
        raise ValueError("invalid Hermite nodes")
    scale, unit = 1 << 246, 1 << 88
    p, err = [F(0)], F(0)
    for j in nums:
        r = F(j, den)
        b = [1, -1]
        for k in nums:
            if k != j:
                b = times(b, [k * k, -2 * k * den, den * den])
        value = evalpoly(b, r)
        b = [x / value for x in b]
        slope = evalpoly(derivative(b), r)
        h = times(b, [1 + slope * r, -slope])
        lo, hi = ln_bounds(r, 253)
        y = F(lo * scale // 1, scale)
        delta = F(-(-hi * scale // 1), scale) - y
        err += delta * sum(map(abs, h))
        p = add(add(p, h, y), times(b, [-1, 1 / r]))
    if err > F(1, unit):
        raise ArithmeticError("logarithm enclosure too wide")
    return [F(-(-a * unit // 1) + (i == 0), unit) for i, a in enumerate(p)]


def expectation(p, table=None):
    a = series_table() if table is None else table
    if len(p) > len(a):
        raise ValueError("not enough moments")
    z = [sum(p)]
    for j in range(1, len(p)):
        c = sum(p[k] * F(comb(2 * k, k + j), comb(2 * k, k)) for k in range(j, len(p)))
        z = add(z, a[j], -2 * c)
    return z


def to_bernstein(p, a, b):
    # Compose with a+(b-a)u, then convert monomials to Bernstein coordinates.
    d = len(p) - 1
    c = [F(0)] * (d + 1)
    for i, t in enumerate(p):
        for j in range(i + 1):
            c[j] += t * comb(i, j) * a ** (i - j)
    unit = 1 << 112
    c = [v * (b - a) ** i / comb(d, i) for i, v in enumerate(c)]
    return [
        F(-(-sum(comb(i, j) * c[j] for j in range(i + 1)) * unit // 1), unit)
        for i in range(d + 1)
    ]


def split(row):
    # Subdivide dyadic upper bounds with directed rounding.
    unit = 1 << 112
    v = [int(c * unit) for c in row]
    if any(j != c * unit for j, c in zip(v, row)):
        raise ArithmeticError("non-dyadic input")
    l, r = [v[0]], [v[-1]]
    while len(v) > 1:
        v = [(x + y + 1) // 2 for x, y in zip(v, v[1:])]
        l.append(v[0])
        r.append(v[-1])
    return [F(j, unit) for j in l], [F(j, unit) for j in reversed(r)]


def z(y):
    return (4 * y / (1 + y) ** 2) ** 2


def log_slope_low(a, b):
    # z' is positive and decreasing for 1/4 <= y <= 1/2.
    if not F(1, 4) <= a <= b <= F(1, 2):
        raise ValueError("interval")
    u = z(b)
    unit = 1 << 112
    term = unit
    s = 0
    for j in range(1, 161):
        term = -((-term * (2 * j - 1) ** 2) // (4 * j * j))
        s += term
        term = -((-term * u.numerator) // u.denominator)
    top = (s + term / (1 - u)) / unit
    return -2 * b / (1 - b * b) - 8 * a * (1 - a) * top / (1 + a) ** 5


def check_slope(row, a, b, depth=14):
    gap = log_slope_low(a, b) - max(row)
    if gap > 0:
        return gap, 1
    if depth <= 0:
        raise ArithmeticError((float(a), float(b), float(gap)))
    l, r = split(row)
    m = (a + b) / 2
    c, i = check_slope(l, a, m, depth - 1)
    d, j = check_slope(r, m, b, depth - 1)
    return min(c, d), i + j


def certify(q0=F(56054, 100000), q1=F(571, 1000)):
    a, b = q0 * q0, q1 * q1
    p = majorant()
    Q = expectation(p)
    lo = log_integral_factor(1 - a * a, z(a), 160, 105)[0]
    gap = ln_bounds(lo, 100)[0] - evalpoly(Q, a)
    if gap <= 0:
        raise ArithmeticError(("log gap", float(gap)))
    slope, count = check_slope(to_bernstein(derivative(Q), a, b), a, b)
    return gap, slope, count


if __name__ == "__main__":
    g, d, n = certify()
    print("log gap", float(g), "derivative gap", float(d), "intervals", n)
