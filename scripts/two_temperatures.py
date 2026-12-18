"""Certified expansion from the cold and hot endpoints of one spectral disk.

Physical X=exp(-2H)=w**2, Y=exp(-4K)=q**2.  Exact rational arithmetic is
used below. The physical parameters in evaluate() are w and Y. The endpoint
parameter b is rational for the examples and may also be supplied directly.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb

from packed_perimeters import polynomials
from rational_functions import log_interval, rational_root
from strip_bounds import decimal_end


def low(n):
    """Low-temperature g_d(X) stored by (area exponent a, semiperimeter d)."""
    return polynomials(n)


def high_coefficient(h, k, a):
    """[X^a] h_k, given its polynomial in S=X/(1+X)^2."""
    if k == 0:
        return F((-1) ** (a - 1), a)
    return sum(
        (
            (-1) ** (a - j) * comb(a + j - 1, a - j) * h.get((k, j), F(0))
            for j in range(1, min(k, a) + 1)
        ),
        F(0),
    )


def recover(g, n):
    """Recover [X^a] f(Y) for a<=n and all high-temperature h_k, k<=n.

    Only g[a,d] with d<=a is read. The unknown part is Y^(a+1) times
    a polynomial of degree < a. Divide its prescribed jet at Y=1 by Y^(a+1).
    """
    field, h = {}, {}
    for a in range(1, n + 1):
        c = [F(g.get((a, d), 0)) for d in range(a + 1)] + [F(0)] * a
        residual = [
            high_coefficient(h, k, a) - sum(comb(d, k) * c[d] for d in range(k, a + 1))
            for k in range(a)
        ]
        for j in range(a):
            v = sum(
                (-1) ** (j - k) * comb(a + j - k, j - k) * residual[k]
                for k in range(j + 1)
            )
            for i in range(j + 1):
                c[a + 1 + i] += v * comb(j, i) * (-1) ** (j - i)
        field[a] = tuple(c)
        for m in range(1, a + 1):
            j = sum(comb(d, a) * field[m][d] for d in range(a, 2 * m + 1))
            h[a, m] = j - high_coefficient(h, a, m)
    return field, h


@lru_cache(None)
def data(n):
    g = low(n)
    field, h = recover(g, n)
    return g, field, h


def parameter(Y, w):
    Y, w = F(Y), F(w)
    c = (2 * Y - 1) * w / (1 + w * w)
    return 2 * c / (1 + rational_root(1 - 4 * c * c))


def physical(b, w):
    """Return Y=q^2 and the product of the two Blaschke factors."""
    b, w = F(b), F(w)
    if not abs(b) < w < 1:
        raise ValueError("the physical target requires |b|<w<1")
    return (1 + b * (1 + w * w) / (w * (1 + b * b))) / 2, (w * w - b * b) / (
        1 - b * b * w * w
    )


def add(x, y):
    return [a + b for a, b in zip(x, y)]


def scale(x, c):
    return [a * c for a in x]


def mul(x, y):
    out = [F(0)] * len(x)
    for i, a in enumerate(x):
        if a:
            for j in range(len(x) - i):
                if y[j]:
                    out[i + j] += a * y[j]
    return out


def inv(x):
    out = [F(1) / x[0]]
    for k in range(1, len(x)):
        out.append(-out[0] * sum(x[i] * out[k - i] for i in range(1, k + 1)))
    return out


def root(x):
    out = [rational_root(x[0])]
    for k in range(1, len(x)):
        out.append(
            (x[k] - sum(out[i] * out[k - i] for i in range(1, k))) / (2 * out[0])
        )
    return out


def log_series(x):
    """Drop the constant term. log(1+b^2) is restored as an interval."""
    d = [j * x[j] for j in range(1, len(x))] + [F(0)]
    v = mul(d, inv(x))
    return [F(0)] + [v[j - 1] / j for j in range(1, len(x))]


def powers(x, m):
    p = [[F(1)] + [F(0)] * (len(x) - 1)]
    for _ in range(m):
        p.append(mul(p[-1], x))
    return p


def series(b, n):
    """Return E and O jets for pressure and M, plus 1/sqrt(X).

    b is nonnegative here. E=(hot+cold)/2, O=(hot-cold)/(2 sqrt(X)).
    The omitted log(1+b^2) contributes half that constant to E and half
    the constant times 1/sqrt(X) to O.
    """
    b = F(b)
    if not (0 < b < 1 and n >= 1):
        raise ValueError("positive b and n required")
    g, _, h = data(n)
    p = b * b
    zero = [F(0)] * (n + 1)
    one, t = zero.copy(), zero.copy()
    one[0], t[1] = F(1), F(1)
    den = inv(add(one, scale(t, p)))
    X = mul(add(scale(one, p), t), den)
    iw = inv(root(X))
    yc = scale(add(one, scale(mul(mul(add(one, t), den), iw), -b)), F(1, 2))
    assert yc[0] == 0
    d = inv(add(one, X))
    S = mul(X, mul(d, d))
    M0 = mul(add(one, scale(X, -1)), d)
    xp = powers(X, max((a for a, k in g), default=0))
    sp, yp = powers(S, n), powers(yc, n)
    pc, mc, ph, mh = zero.copy(), one.copy(), log_series(add(one, X)), M0.copy()
    for (a, k), c in g.items():
        part = scale(mul(xp[a], yp[k]), c)
        pc, mc = add(pc, part), add(mc, scale(part, -2 * a))
    for (k, j), c in h.items():
        if c:
            part = scale(mul(sp[j], yp[k]), (-1) ** k * c)
            ph, mh = add(ph, part), add(mh, scale(mul(part, M0), -2 * j))

    def split(x, y):
        return (
            scale(add(x, y), F(1, 2)),
            scale(mul(add(x, scale(y, -1)), iw), F(1, 2)),
        )

    return split(ph, pc), split(mh, mc), iw


def value(c, t):
    v = F(0)
    for x in reversed(c):
        v = x + t * v
    return v


def rough_log(x, bits):
    """Bound log(x) by dyadics. The final rounding simplifies later sums."""
    a, b = log_interval(x, terms=max(36, (bits + 2) // 3 + 2))
    unit = 1 << bits
    return F((a * unit) // 1, unit), -F((-b * unit) // 1, unit)


def evaluate(b, w, n, bits=160):
    """Enclosures, including the tail and both logarithms, for Y,w from b,w."""
    b, w = F(b), F(w)
    if n < 1:
        raise ValueError("n>=1 required")
    y, t = physical(b, w)
    p = b * b
    lo, hi = rough_log(1 / (y * w * w), bits)
    if b == 0:
        # Both temperature endpoints coalesce at w=0. Use the regular
        # strong-field polynomial f_j(Y) recovered from the same data.
        _, field, _ = data(n)
        c = [value(field[j], y) for j in range(1, n + 1)]
        P = value([F(0)] + c, t)
        M = value([F(1)] + [-2 * j * v for j, v in enumerate(c, 1)], t)
        dp, dm = t ** (n + 1) / ((n + 1) * (1 - t)), 2 * t ** (n + 1) / (1 - t)
        return (lo / 2 + P - dp, hi / 2 + P + dp), (M - dm, M + dm)
    (pe, po), (me, mo), iw = series(abs(b), n)
    sign = 1 if b > 0 else -1
    P = value(pe, t) + sign * w * value(po, t)
    M = value(me, t) + sign * w * value(mo, t)
    mult = (1 + sign * w * value(iw, t)) / 2
    c, d = rough_log(
        1 + p,
        bits + max(0, abs(mult.numerator).bit_length() - mult.denominator.bit_length()),
    )
    u, v = sorted((mult * c, mult * d))
    tail = t ** (n + 1) / (1 - t)
    odd = min(1 + p, ((1 + p) / (1 - p)) ** 2 / (n + 1))
    dp = tail * ((1 + p ** (n + 1)) / (n + 1) + w * odd)
    dm = 2 * (1 + w) * tail / (1 + p)
    return (lo / 2 + P + u - dp, hi / 2 + P + v + dp), (M - dm, M + dm)


if __name__ == "__main__":
    for q, w in [
        (F(1, 17), F(11, 17)),
        (F(9, 20), F(1, 4)),
        (F(5, 6), F(8, 27)),
        (F(2, 5), F(3, 5)),
    ]:
        b = parameter(q * q, w)
        print("q,w,b,R", q, w, b, physical(b, w)[1])
        for key, (a, c) in zip(("p", "M"), evaluate(b, w, 10)):
            print(key, decimal_end(a, False, 24), decimal_end(c, True, 24))
