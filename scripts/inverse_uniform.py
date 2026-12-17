"""Critical inverse equation with exact sum rules and an algebraic tail.
mpmath is used for numerical evaluation only. For signs see inverse_sign.py.
"""

from fractions import Fraction as F
from math import comb
from pressure_inverse import load_table, evalpoly


def jet(lam, d):
    # Degree d of (1-w)^(-1/2) * (-log(1-w)/w)^lam.
    lam = F(lam)
    v = [F(1)]
    for i in range(1, d + 1):
        v.append(
            sum(((lam + 1) * k - i) * v[i - k] / (k + 1) for k in range(1, i + 1)) / i
        )
    return [
        sum(v[i - j] * F(comb(2 * j, j), 4**j) for j in range(i + 1))
        for i in range(d + 1)
    ]


def mode(lam, n, d):
    out = [F(0)] * n
    for k, t in enumerate(jet(lam, d)):
        for j in range(n):
            out[j] += t
            t = t * (j - lam - k) / (j + 1)
    return out


def moments(c):
    return -sum(c), -sum((2 * i + 1) * t for i, t in enumerate(c))


def linear_system(n, d):
    p, q = [mode(lam, n, d) for lam in [F(15, 8), F(11, 4)]]
    x, y = moments(p)
    u, v = moments(q)
    return p, q, x, y, u, v, x * v - y * u


def mpq(a):
    from mpmath import mp

    return mp.mpf(a.numerator) / a.denominator


def critical_data():
    from mpmath import mp

    Y = 3 - 2 * mp.sqrt(2)
    J = mp.exp(mp.log(2) / 2 + 2 * mp.catalan / mp.pi - mp.asinh(1))
    c = [
        (Y * (1 - Y)) ** n * evalpoly(row, 1 / Y - 1) / J ** (2 * n - 1)
        for n, row in enumerate(load_table()[1:], 1)
    ]
    return J, c


def exp_list(k):
    if k < 2 or k > 5:
        raise ValueError("choose 2..5 modes")
    return [F(i, 8) for i in (15, 22, 23, 29, 30)[:k]]


def multipliers(n, d, k):
    """Exact inverse of the k moment equations with rational coefficients."""
    ps = [mode(s, n, d) for s in exp_list(k)]
    A = [
        [sum((2 * j + 1) ** i * c for j, c in enumerate(p)) for p in ps]
        + [F(int(i == j)) for j in range(k)]
        for i in range(k)
    ]
    for i in range(k):
        pivot = next((j for j in range(i, k) if A[j][i]), None)
        if pivot is None:
            raise ArithmeticError("singular moment matrix")
        A[i], A[pivot] = A[pivot], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for j in range(k):
            if j != i:
                A[j] = [v - A[j][i] * u for v, u in zip(A[j], A[i])]
    return ps, [r[k:] for r in A]


def div_power(a, k):
    # Polynomial quotient by (1-v)^k. Moment equations kill the remainder.
    a = a.copy()
    for _ in range(k):
        for i in range(len(a) - 1, 0, -1):
            a[i - 1] += a[i]
        a = [-t for t in a[1:]]
    return a


def horner(a, x):
    y = z = 0
    for v in a[::-1]:
        z = y + x * z
        y = v + x * y
    return y, z


class Critical:
    def __init__(self, n=46, d=8, k=2):
        from mpmath import mp

        self.n = n
        self.d = d
        J, c = critical_data()
        if not 1 <= n <= len(c) or d < 0:
            raise ValueError("order")
        self.J = J
        self.k = k
        ps, R = multipliers(n, d, k)
        right = [
            sum((2 * j + 1) ** i * c[j] for j in range(n))
            + (-1) ** i * J
            - 2 * (i == 0)
            for i in range(k)
        ]
        coeff = [sum(mpq(x) * t for x, t in zip(row, right)) for row in R]
        self.L = L = coeff[0]
        self.T = coeff[1]
        self.modes = [
            (mpq(lam), coef, list(map(mpq, jet(lam, d))))
            for lam, coef in zip(exp_list(k), coeff)
        ]
        self.h = [
            c[i] - sum(a * mpq(p[i]) for a, p in zip(coeff, ps)) for i in range(n)
        ]
        z = [J, -2] + [0] * (2 * n - 1)
        z[2::2] = self.h
        self.poly = div_power(z, k)
        if L <= 0:
            raise ArithmeticError("nonpositive leading term")
        self.amplitude = mp.mpf(8) / 15 * L ** (-mp.mpf(8) / 15)

    def equation(self, delta):
        from mpmath import mp

        if delta == 0:
            return mp.zero, mp.zero
        v = mp.exp(-delta)
        r = -mp.expm1(-delta)
        w = -mp.expm1(-2 * delta)
        h, hp = horner(self.poly, v)
        G = r**self.k * h / v
        D = self.k * r ** (self.k - 1) * h + G - r**self.k * hp
        for s, c, row in self.modes:
            a, b = horner(row, w)
            z = c * v * w**s
            G += z * a
            D += z * ((2 * v**2 * s / w - 1) * a + 2 * v**2 * b)
        return G, D

    def solve(self, h, steps=125):
        # Results are floating estimates. Strict monotonicity for n=46,d=8
        # follows separately from the rational certificate.
        from mpmath import mp

        h = mp.mpf(h)
        if h <= 0:
            raise ValueError("positive H")
        val = 4 * mp.sinh(h / 2) ** 2
        l = mp.mpf(0)
        u = min(2 * h, 2 * h ** (mp.mpf(16) / 15))
        while self.equation(u)[0] < val:
            u *= 2
        for _ in range(steps):
            r = (l + u) / 2
            if self.equation(r)[0] < val:
                l = r
            else:
                u = r
        delta = (l + u) / 2
        return delta, 2 * mp.sinh(h) / self.equation(delta)[1]


def pure_tail(n):
    # Alternative estimate using m^(-1-s) instead of algebraic modes.
    from mpmath import mp

    J, c = critical_data()
    b = mp.mpf(15) / 8

    def z(s):
        return 2 ** (-s) * mp.zeta(s, n + mp.mpf("0.5"))

    x, y = moments(c[:n])
    L, T = mp.lu_solve([[z(b + 1), z(2 * b)], [z(b), z(2 * b - 1)]], [x + 2 - J, y + J])
    return (2 / b) * (2 / (mp.gamma(-b) * L)) ** (1 / b)


if __name__ == "__main__":
    from mpmath import mp
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=46)
    parser.add_argument("--degree", type=int, default=8)
    parser.add_argument("--modes", type=int, default=2)
    parser.add_argument(
        "--field", nargs="*", default=["1e-24", "1e-6", "0.01", "0.2", "1", "5"]
    )
    opts = parser.parse_args()
    mp.dps = 70
    J, c = critical_data()
    for n in sorted(set([i for i in (24, 32, 40) if i < opts.n] + [opts.n])):
        f = Critical(n, opts.degree, opts.modes)
        m = 2 * n - 1
        print(
            "n",
            n,
            "scaled",
            mp.nstr(c[n - 1] * m ** (mp.mpf(23) / 8), 13),
            "amplitude",
            mp.nstr(f.amplitude, 12),
            "power tail",
            mp.nstr(pure_tail(n), 12),
        )
    print("L,T", mp.nstr(f.L, 14), mp.nstr(f.T, 14))
    for h in opts.field:
        x = mp.mpf(h)
        delta, M = f.solve(x)
        print(
            "h",
            h,
            "dp",
            mp.nstr(delta, 16),
            "M",
            mp.nstr(M, 16),
            "M/h^(1/15)",
            mp.nstr(M / x ** (mp.mpf(1) / 15), 16),
        )
