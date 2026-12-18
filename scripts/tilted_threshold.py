"""Check the field derivative of the tilted threshold and its infinite-field limit.
Run with Python and SymPy. Coefficients are from the raw width-ten table and
the explicitly determined degree-nine numerator.
"""

from fractions import Fraction as F
from math import sqrt, pi

from family_closed import numerators
from period_inputs import ROOT, read, RAW
from single_diagonal import shape


def first():
    import sympy as sp

    s, Y, z, v = sp.symbols("s Y z v")
    S = 1 + s * z + z * z
    alpha = Y * (1 - Y)
    b = (1 - Y) / Y * (s - 1 / s)
    tab = read(RAW)["coeff"]
    plane = read(ROOT / "pressure46.json")["rows"][3]

    def row(k):
        return sum((a - b) * Y**i for i, (a, b) in enumerate(zip(tab[k][3], plane)))

    A = sp.factor(
        sp.Rational(2, 3) * (row("2,0") * s + row("1,1")) / (alpha**2 * (s + 2))
    )
    p = numerators()[1]
    P = (
        sum(
            z**i * s ** int(e) * Y**k * c
            for i, r in enumerate(p["rows"])
            for e, a in r.items()
            for k, c in enumerate(a)
        )
        / p["denominator"]
    )
    F0 = -s * z / (alpha * S) * (1 - b * z)
    F1 = P / (Y**3 * (1 - Y) * S**2 * (1 - z * z) ** 2)
    Q = sp.cancel(
        F1
        - A * z * S / (1 - z * z) * sp.diff(F0, z)
        - A * z * (s + 2) / (4 * (1 - z) ** 2) * F0
    )
    assert Q.as_numer_denom()[1].subs(z, 1) != 0
    y0 = (s * s - 1) / (s * s + s - 1)

    def at(f):
        return sp.factor(f.subs(z, 1).subs(Y, y0))

    y1 = sp.factor(-at(Q) / at(sp.diff(F0, Y)))
    ds = sp.factor(-(s * s - 4) * (s + 2) / 2 * at(sp.diff(A, s)))
    assert sp.cancel(ds - s * s * (s - 2) / (s * s + s - 1) ** 2) == 0
    tot = sp.factor(y1 + ds * sp.diff(y0, s))
    poly = (
        4 * s**9
        + 11 * s**8
        - 12 * s**7
        - 47 * s**6
        + 6 * s**5
        + 70 * s**4
        + 10 * s**3
        - 47 * s**2
        - 8 * s
        + 12
    )
    assert (
        sp.cancel(tot + s * poly / ((s * s - 1) * (s + 2) * (s * s + s - 1) ** 4)) == 0
    )
    assert tot.subs(s, 2) == -sp.Rational(152, 375)
    eq = sp.factor(tot.subs(s, 2 * (1 + v * v) / (1 - v * v)))
    assert sp.diff(eq, v, 2).subs(v, 0) / 2 == -sp.Rational(5984, 5625)
    return A, ds, tot, sp.series(eq, v, 0, 6)


def probe(v, lengths=(64, 256, 512)):
    s = 2 * (1 + v * v) / (1 - v * v)
    Y = (s * s - 1) / (s * s + s - 1)
    D = (1 - v * v) / 2
    dd = (s - 2) * ((s * s + 1) / (s * (s * s - 1))) ** 2
    lam = sqrt(1 + 2 * dd / D)
    values = []
    for l in lengths:
        if (l * v).denominator != 1:
            raise ValueError("noninteger displacement")
        j = int(l * v)
        g = (1 - Y) / Y
        y = F(0)
        for c in reversed(shape(l, j)):
            y = y * g + c
        val = y / (s + 2) ** l * ((1 + v) / (1 - v)) ** j
        values.append(float(val) * sqrt(pi * l * D / 2))
    return Y, values, 1 / (2 * lam) - 0.25


if __name__ == "__main__":
    for result in first():
        print(result)
    for v in (F(0), F(1, 16), F(1, 8), F(1, 4)):
        print(v, *probe(v))
