"""Diagonal pressure detector, finite bounds and zero-activity limits."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from intervals import I
from field_series import enclose


from period_inputs import ROOT, RAW, read


@lru_cache(None)
def central(n):
    return F(comb(2 * n, n), 4**n)


def residual(d, n):
    """f[j] at X=0, with f[0] a placeholder. Uses the recurrence, no integration."""
    d = F(d)
    if not -1 < d < 1 or n < 0:
        raise ValueError("residual arguments")
    u = 1 - d * d
    out = [None]
    C = F(1, 2)
    for j in range(1, n + 1):
        C = (C + d * central(j - 1) / 2) / u
        out.append(C - F(1, 4) - central(j) / 2)
    return out


def weights(l, k):
    """k>=1. Apply these weights to E[l+i]-1/4 to estimate d."""
    if l < 1 or k < 1:
        raise ValueError("positive l,k")
    return [
        F((-1) ** (k - i) * comb(k, i) * comb(l + i + k - 1, k - 1), k) / central(l + i)
        for i in range(k + 1)
    ]


def transformed(l, k, ev):
    return sum(w * (ev(l + i) - F(1, 4)) for i, w in enumerate(weights(l, k)))


def series_inputs(l, L, m, Y, N, source=RAW):
    """Return q V[j], coefficient of X^n multiplied by n*den(Y)^(2n)."""
    tab = read(source)
    if not (0 < Y < 1 and 1 <= l <= L <= m <= tab["m"] and 1 <= N <= tab["D"]):
        raise ValueError("box or parameters")
    q = L * (2 * m + 1 - L)
    num, den = Y.numerator, Y.denominator

    @lru_cache(None)
    def column(a, b):
        line = tab["coeff"][f"{a},{b}"]
        out = []
        for n in range(N + 1):
            r = sum(c * num**i * den ** (2 * n - i) for i, c in enumerate(line[n]) if c)
            if abs(r) > den ** (2 * n):
                raise ArithmeticError("coefficient")
            out.append(r)
        return out

    rows = []
    for j in range(l, L + 1):
        coeff = {(m, m): q - j * (2 * m + 1 - j)}
        for h in range(j - m, m + 1):
            key = tuple(sorted((abs(j - h), abs(h)), reverse=True))
            coeff[key] = coeff.get(key, 0) + j
        assert sum(coeff.values()) == q and min(coeff.values()) >= 0
        cols = [(c, column(*key)) for key, c in coeff.items() if c]
        rows.append([sum(c * v[n] for c, v in cols) for n in range(N + 1)])
    return q, rows


def input_intervals(l, L, m, Y, X, N, source=RAW):
    """Enclose q*V[j] by summing integer rows, then add independent tails."""
    if not 0 < X < 1:
        raise ValueError("activity")
    q, rows = series_inputs(l, L, m, Y, N, source)
    x = X / Y.denominator**2
    tail = q * X ** (N + 1) / ((1 - X) * (N + 1))
    out = []
    for row in rows:
        v = sum(row[n] * x**n / n for n in range(1, N + 1))
        out.append(I(v - tail, v + tail))
    return q, out


def detector(l, Y, X, source=RAW, N=41):
    m = (5 * l + 2) // 3 + 5
    q, v = input_intervals(l, l + 4, m, Y, X, N, source)
    a, b, c = [v[i] - v[i + 1] for i in range(3)]
    r = b / a
    return (a * c - b * b) / (a * b * b * (I(1) - r * r))


def det(A):
    """Exact determinant with row pivoting."""
    z = [list(map(F, r)) for r in A]
    d = F(1)
    for j in range(len(z)):
        i = next((i for i in range(j, len(z)) if z[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            z[j], z[i] = z[i], z[j]
            d = -d
        v = z[j][j]
        d *= v
        for i in range(j + 1, len(z)):
            a = z[i][j] / v
            for h in range(j + 1, len(z)):
                z[i][h] -= a * z[j][h]
    return d


def leading(l, b, d):
    """Leading ratio in powers of R, assuming previous minor nonzero."""
    if l < 1 or b < 2:
        raise ValueError("l,b")
    a = residual(d, l + 2 * b - 4)

    def hankel(k):
        return det([[a[l + i + j] for j in range(k)] for i in range(k)])

    return hankel(b - 1) / hankel(b - 2)


def idet(v, k, bits=400):
    """Interval Schur complements. Fall back to an exception if a pivot is uncertain."""
    mat = [[v[i + j].round(bits) for j in range(k)] for i in range(k)]
    out = I(1)
    for j in range(k):
        p = mat[j][j]
        out = out * p
        for i in range(j + 1, k):
            z = mat[i][j] / p
            for h in range(j + 1, k):
                mat[i][h] = (mat[i][h] - z * mat[j][h]).round(bits)
    return out


def deviations(l, b, m, Y, X, source=RAW, N=41):
    """Rigorous signs of finite estimates, using the plane table for comparison."""
    q, vals = input_intervals(l, l + 2 * b - 2, m, Y, X, N, source)
    plane = I(*enclose(Y, X, table=ROOT / "pressure46.json")["P"])
    v = [a - plane * q for a in vals]
    out = []
    for k in range(2, b + 1):
        # For this independent comparison the exact unknown pressure cancels
        # in second differences. Subtracting its enclosure only in the numerator
        # keeps errors from the large common constant small.
        t = [vals[i] - 2 * vals[i + 1] + vals[i + 2] for i in range(2 * k - 3)]
        out.append(idet(v, k) / idet(t, k - 1) / q)
    return out


if __name__ == "__main__":
    X = F(1, 64)
    for Y in (F(1, 4), F(1, 2), F(3, 5), F(2, 3), F(9, 10)):
        v = [detector(j, Y, X) for j in range(1, 4)]
        print("Y", Y, "E", *[a.text(10) for a in v])
        for k in (1, 2):
            print("  k", k, "weighted", transformed(1, k, lambda j: v[j - 1]).text(10))
    for d in (F(-1, 3), F(0), F(1, 5)):
        for l in (8, 32, 128):
            print(
                "d",
                d,
                "l",
                l,
                "signs for k=3..9",
                [1 if leading(l, k, d) > 0 else -1 for k in range(3, 10)],
            )
