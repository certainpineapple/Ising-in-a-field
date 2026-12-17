"""Directed rational bounds on the six powers and all susceptibility signs
of the critical approximant. The true limiting amplitude is not enclosed.
"""

from fractions import Fraction as F
from math import comb
from inverse_bounds import down, up
from intervals import ln_bounds, decimal
from inverse_sign import critical_J
from pressure_inverse import series_table, evalpoly

default_modes = (7, -1, -4, -8, -9, -12)

bits = 155


def enclose(a, b):
    return down(a, bits), up(b, bits)


def point(x):
    return F(x), F(x)


def subtract(x, y):
    return enclose(x[0] - y[1], x[1] - y[0])


def product(x, y):
    z = [a * b for a in x for b in y]
    return enclose(min(z), max(z))


def divide(x, y):
    if y[0] <= 0 <= y[1]:
        raise ArithmeticError("pivot includes zero")
    return product(x, (1 / y[1], 1 / y[0]))


def solve(rows):
    n = len(rows)
    for j in range(n):
        pivot = rows[j][j]
        rows[j] = [divide(x, pivot) for x in rows[j]]
        for i in range(n):
            if i == j:
                continue
            a = rows[i][j]
            rows[i] = [subtract(x, product(a, y)) for x, y in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def row(s, n):
    a = [F(1)]
    for j in range(n):
        a.append(a[-1] * (s + j) / (j + 1))
    return a


def full(s):
    """I_s(1) split at x=1-(15/16)^15. Use |(s)_j/j!| <= 1."""
    if not -1 < s < 1 or (15 * s).denominator != 1:
        raise ValueError("unsupported power")
    v = F(15, 16) ** 15
    x = 1 - v
    n = 2 * bits
    c = row(s, n)
    a = sum(c[j] * x**j / j for j in range(1, n + 1))
    b = F(15, 16) ** int(15 * (1 - s)) * sum(v**j / (j + 1 - s) for j in range(n))
    d = sum(v**j / j for j in range(1, n + 1))
    err = (x ** (n + 1) / v + 2 * v**n / x) / n
    return enclose(a + b - d - err, a + b - d + err)


def diff(a, n, j):
    return sum((-1) ** l * comb(j, l) * a[n + l] for l in range(j + 1))


def rf(x, n):
    v = F(1)
    for i in range(n):
        v *= x + i
    return v


def data(n):
    lo, hi, r, t = critical_J(bits + 20)
    total = enclose(
        2 * ln_bounds(2 / hi, bits + 5)[0], 2 * ln_bounds(2 / lo, bits + 5)[1]
    )
    y = 3 - 2 * r
    raw = series_table()
    if n >= len(raw):
        raise ValueError("order")
    a = [F(0)] + [evalpoly(p, y) for p in raw[1 : n + 1]]
    result = []
    for j in range(n + 1):
        u = (
            comb(2 * j, j) - 2 * sum(comb(2 * j, j + k) * a[k] for k in range(1, j + 1))
        ) / F(4**j)
        # A_j(Y) lies in [0,1] and has degree at most 2j. Apply Markov on [0,1].
        e = 16 * j * j * (t - r)
        result.append(enclose(u - e, u + e))
    return total, result


def verify(n=46, k=6):
    if not 2 <= k <= len(default_modes) or n < k:
        raise ValueError("n or k")
    total, a = data(n)
    s = [F(z, 15) for z in default_modes[:k]]
    m = n + 2 - k
    c = [row(z, m) for z in s]
    ref = c[0][m]
    rows = []
    for j in range(k - 1):
        l, h = [[v[(i + b) % 2] for i, v in enumerate(a[m:])] for b in (0, 1)]
        rhs = product(point(rf(m + 1, j) / ref), (diff(l, 0, j), diff(h, 0, j)))
        rows.append([point(rf(1 - z, j)) for z in s] + [rhs])
    last = []
    for z, v in zip(s, c):
        rem = subtract(full(z), point(sum(v[j] / j for j in range(1, m))))
        last.append(divide(rem, point(v[m])))
    rhs = subtract(total, tuple(sum(a[j][i] / j for j in range(1, m)) for i in (0, 1)))
    rows.append(last + [divide(rhs, point(ref))])
    C = solve(rows)
    margin = (1 - 2 * s[0]) * C[0][0] - sum(
        abs(1 - 2 * z) * max(map(abs, v)) for z, v in zip(s[1:], C[1:])
    )
    if margin <= 0:
        raise ArithmeticError("tail not certified")
    # Check the finite head via A_n as well, independently of the all-Y sign test.
    for j in range(m):
        if (2 * j + 1) * a[j][0] <= 2 * (j + 1) * a[j + 1][1]:
            raise ArithmeticError(("head not certified", j))
    return C, margin


if __name__ == "__main__":
    for k in (2, 4, 6):
        C, r = verify(k=k)
        print(
            k,
            "approximant amplitude",
            decimal(C[0][0], 18, False),
            decimal(C[0][1], 18, True),
            "tail sign margin >=",
            decimal(r, 10, False),
        )
