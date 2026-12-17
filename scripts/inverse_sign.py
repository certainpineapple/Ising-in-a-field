"""Rational sign check for all coefficients of the completed algebraic formula.
No floating-point inputs. The check concerns the approximant, not all true D_n.
"""

from fractions import Fraction as F
from math import comb
from inverse_bounds import down, up, sqrt_down
from inverse_uniform import linear_system, jet, exp_list, multipliers
from pressure_inverse import load_table, evalpoly
from intervals import decimal


def atan(z, n):
    a = sum((-1) ** j * z ** (2 * j + 1) / (2 * j + 1) for j in range(2 * n))
    return a, a + z ** (4 * n + 1) / (4 * n + 1)


def critical_J(bits=150):
    # Catalan's constant by integrating -log(x)/(1+x^2) on [0,1].
    if bits < 8:
        raise ValueError("at least eight bits required")
    n = bits + 10
    c = [F(1, (2 * j + 1) ** 2) for j in range(n)]
    g = F(0)
    for j in range(n):
        g += c[0] / 2 ** (j + 1)
        c = [x - y for x, y in zip(c, c[1:])]
    a, b = atan(F(1, 5), n // 6 + 1)
    u, v = atan(F(1, 239), n // 12 + 1)
    pl, ph = 16 * a - 4 * v, 16 * b - 4 * u
    l = down(2 * g / ph, bits)
    h = up(2 * (g + F(1, 2**n)) / pl, bits)
    if not 0 < l < h < 1:
        raise ArithmeticError("inadequate precision")
    # Exponential on (0,1), geometric upper bound after n terms.
    x = y = L = H = F(1)
    for i in range(1, n + 1):
        x *= l / i
        y *= h / i
        L += x
        H += y
    H += 2 * y * h / (n + 1)
    r = sqrt_down(F(2), bits)
    s = r + F(1, 2**bits)
    return down((2 - s) * L, bits), up((2 - r) * H, bits), r, s


def term_bounds(n, bits=150, count=2):
    l, h, r, s = critical_J(bits)
    Y0, Y1 = 3 - 2 * s, 3 - 2 * r
    v0, v1 = 2 + 2 * r, 2 + 2 * s
    B = load_table()
    if not 1 <= n < len(B) or not 0 < Y0 <= Y1 < F(1, 2):
        raise ValueError("order or precision")
    active = [
        [(-1) ** j * r - 2 * (j == 0) for r in ((l, h) if j % 2 == 0 else (h, l))]
        for j in range(count)
    ]
    for i, row in enumerate(B[1 : n + 1], 1):
        if not all(w >= 0 for w in row):
            raise ArithmeticError("sign of B")
        m = 2 * i - 1
        u = down((Y0 * (1 - Y0)) ** i * evalpoly(row, v0) / h**m, bits)
        v = up((Y1 * (1 - Y1)) ** i * evalpoly(row, v1) / l**m, bits)
        if not 0 < u <= v:
            raise ArithmeticError("head coefficient")
        for k, row in enumerate(active):
            row[0] += m**k * u
            row[1] += m**k * v
    return [(-hi, -lo) for lo, hi in active]


def absolute_ratio(lam, N, d):
    if N <= lam + d:
        raise ValueError("too few terms")
    r = F(1)
    for j in range(1, d + 1):
        r *= (lam + j) / (N - lam - j)
    return r


def base(lam, N):
    a = F(1)
    for i in range(N):
        a *= F(i - lam, i + 1)
    return a


def verify(n=46, d=8, bits=150):
    if not 1 <= n < len(load_table()) or d < 0:
        raise ValueError()
    p, q, x, y, u, v, det = linear_system(n, d)
    a, b = term_bounds(n, bits)
    ls = [(r * v - s * u) / det for r in a for s in b]
    ts = [(s * x - r * y) / det for r in a for s in b]
    low = min(ls)
    top = max(map(abs, ts))
    f, g = F(15, 8), F(11, 4)

    def rest(t):
        return sum(
            abs(c) * absolute_ratio(t, n, i) for i, c in enumerate(jet(t, d)) if i
        )

    # The absolute ratio |(-1)^j binom(g,j) / binom(f,j)| decreases
    # for j>=n, as do the ratios with exponent raised by i.
    margin = low * (1 - rest(f)) - top * abs(base(g, n) / base(f, n)) * (1 + rest(g))
    if low <= 0 or margin <= 0:
        raise ArithmeticError("insufficient sign margin")
    return (min(ls), max(ls)), (min(ts), max(ts)), margin


def certify(n=46, d=8, k=3, bits=150):
    if not 1 <= n < len(load_table()) or d < 0:
        raise ValueError("order or degree")
    exps = exp_list(k)
    _, inverse = multipliers(n, d, k)
    rhs = term_bounds(n, bits, k)
    coeff = [
        (
            sum(min(-a * x, -a * y) for a, (x, y) in zip(row, rhs)),
            sum(max(-a * x, -a * y) for a, (x, y) in zip(row, rhs)),
        )
        for row in inverse
    ]
    floor = coeff[0][0]
    b = exps[0]
    margin = floor
    for j, (s, (l, u)) in enumerate(zip(exps, coeff)):
        extra = sum(
            abs(a) * absolute_ratio(s, n, i) for i, a in enumerate(jet(s, d)) if i or j
        )
        margin -= max(abs(l), abs(u)) * abs(base(s, n) / base(b, n)) * extra
    if floor <= 0 or margin <= 0:
        raise ArithmeticError("sign not certified")
    return coeff, margin


if __name__ == "__main__":
    L, T, bound = verify()
    for name, (l, h) in [("L", L), ("T", T)]:
        print(name, decimal(l, 16, False), decimal(h, 16, True))
    print(
        "tail lower coefficient relative to basic binomial", decimal(bound, 12, False)
    )
    for k in range(2, 6):
        c, m = certify(k=k)
        print(
            "modes",
            k,
            "margin",
            decimal(m, 10, False),
            "lead",
            decimal(c[0][0], 14, False),
        )
