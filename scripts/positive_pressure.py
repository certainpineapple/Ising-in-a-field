"""Finite two-sided pressure and magnetization certificates from positive quadratic
forms. Only rational arithmetic and proved interval bounds enter the inequalities.
See the paper on positive quadratic forms.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from intervals import I, ln_bounds, upper_root
from filter_bounds import rectangle
from field_series import enclose


def square(f):
    return [
        sum(f[i] * f[j - i] for i in range(max(0, j + 1 - len(f)), min(j + 1, len(f))))
        for j in range(2 * len(f) - 1)
    ]


def optimal(v, d):
    """Minimize the midpoint form subject to f(1)=1. A bad midpoint is harmless."""
    c = [(x.l + x.h) / 2 for x in v]
    # Basis 1,(x-1),x(x-1),...,x^(d-1)(x-1)
    dif = [a - b for a, b in zip(c, c[1:])]
    s = [a - b for a, b in zip(dif, dif[1:])]
    A = [s[i : i + d] + [dif[i]] for i in range(d)]
    for i in range(d):
        if A[i][i] <= 0:
            return [F(0)] * d + [F(1)]
        for h in range(i + 1, d):
            q = A[h][i] / A[i][i]
            for j in range(i, d + 1):
                A[h][j] -= q * A[i][j]
    b = [F(0)] * d
    for i in reversed(range(d)):
        b[i] = (A[i][-1] - sum(b[j] * A[i][j] for j in range(i + 1, d))) / A[i][i]
    b = [F(1)] + b + [F(0)]
    f = [x - y for x, y in zip(b, b[1:])]
    assert sum(f) == 1
    return f


def mean(w, v):
    if len(w) != len(v):
        raise ValueError("length")
    return sum(x * c for c, x in zip(w, v))


def kernel(l, d):
    """Integral from 0 to y of the diagonal polynomial kernel times t^(l-1),
    with the factor y^l removed. Coefficients may have either sign.
    """
    out = [F(0)] * (2 * d + 1)
    for j in range(d + 1):
        J = [
            (-1) ** (j - i) * comb(j, i) * comb(l + j + i - 1, j) for i in range(j + 1)
        ]
        for i, c in enumerate(square(J)):
            out[i] += F((l + 2 * j) * c, l + i)
    if out[0] != comb(l + d, d) ** 2 or sum(out) != d + 1:
        raise ArithmeticError("kernel")
    return out


def refined(z, l, d, R):
    """Upper bound on the second tensor contribution, using one common scale."""
    j = l + 2 * d
    c = z[-2] ** (j + 1) / z[-1] ** j - 1
    if c <= 0:
        raise ArithmeticError("nonpositive trace ratio")
    r = R
    for it in range(5):
        y = c / (1 + j * (1 - r))
        if 0 < y < 1:
            r = min(r, upper_root(y, j, 68))
    u = z[-2] / z[-1] * upper_root((1 + y) / (1 + c), j, 86)
    hs = [t * u**i - 1 for i, t in enumerate(z, l)]
    if min(hs) < 0:
        raise ArithmeticError("Perron estimate")
    B = mean(kernel(l, d), hs[:-1])
    if B < 0:
        raise ArithmeticError("negative kernel")
    return r, hs[0], B


def christoffel(L, d, R):
    """Minimize the weighted integral on [0,R] by the Christoffel variational principle."""
    if L < 1 or d < 0 or not 0 < R < 1:
        raise ValueError("weight")
    out = [F(0)] * (d + 1)
    for j in range(d + 1):
        co = [
            F((-1) ** (j - i) * comb(j, i) * comb(L + j + i - 1, j)) / R**i
            for i in range(j + 1)
        ]
        scale = (L + 2 * j) * sum(co)
        for i, a in enumerate(co):
            out[i] += a * scale
    return [c / sum(out) for c in out]


def schedule(X, l, nu=2):
    """Eventually admissible choice without a correlation-length input."""
    if not 0 < X < 1 or l < 3 or nu not in (1, 2):
        raise ValueError("parameters")
    R = X**nu
    j = 1
    while R**j * (j + 1) ** (2 * (j + 1)) >= j ** (2 * j):
        j *= 2
    d = l // j
    n = (l + 2 * d + 1) ** 2
    v = 2 * n * R**l / (1 + R**l)
    if v >= F(1, 2):
        return j, d, n, False
    alpha = comb(l + d, d) ** 2 * v / (2 * (1 - 2 * v))
    return j, d, n, R < (1 + R) * (1 - alpha) / 2


def certificate_values(
    l, d, n, nu, X, pressures, magnets, r, h, cylinders=False, B2=None, trial=None
):
    """Here r >= rho_n, h >= h_n(l). Use the physical field sign afterwards."""
    if (
        not 0 < r < 1
        or not 0 <= h < 1
        or d < 0
        or l < 3
        or n < 3
        or nu not in (1, 2)
        or len(pressures) != 2 * d + 2
        or len(magnets) != 2 * d + 2
    ):
        raise ValueError("inadmissible parameters or no bound h<1")
    crude = comb(l + d, d) ** 2 * h / (2 * (1 - h))
    alpha = crude
    if B2 is not None:
        alpha = min(alpha, B2 / 2 + comb(l + d, d) ** 2 * h**3 / (4 * (1 - h * h)))
    if r + alpha >= 1:
        raise ValueError("pressure positivity test did not pass")
    T = r / (1 - alpha - min((1 - alpha - r) / 2, F(1, l + d + 1)))
    if not r < T < 1 or not T * alpha < T - r:
        raise ArithmeticError("localizer")
    up = pressures[:-1]
    low = [(b - a * T) / (1 - T) for a, b in zip(pressures, pressures[1:])]
    f = optimal(up, d) if trial is None else trial
    g = optimal([-a for a in low], d) if trial is None else trial
    if len(f) != d + 1 or sum(f) != 1:
        raise ValueError("trial polynomial")
    w = square(f)
    z = square(g)
    assert sum(z) == sum(w) == 1
    t = X ** (nu * n)
    ep = 2 * t / (nu * n * (1 + t))
    em = 4 * t / (1 + t) ** 2
    # If only infinite cylinders are provided, first enclose the common-length tori.
    delta = ep if cylinders else F(0)
    U = mean(w, up).h + delta * sum(map(abs, w))
    L = mean(z, low).l - delta * (1 + T) / (1 - T) * sum(map(abs, z))
    if L > U:
        raise ArithmeticError("inconsistent pressure bounds")
    m = mean(w, magnets[:-1])
    B = 2 * nu * n * ((d + 1) * (l + d) + 2 * l * crude) / (1 - alpha)
    dm = B * (U - L) + em * (1 + int(cylinders) * sum(map(abs, w)))
    return dict(
        P=I(L - ep, U + ep),
        M=I(max(0, m.l - dm), min(1, m.h + dm)),
        alpha=alpha,
        crude=crude,
        B2=B2,
        r=r,
        h=h,
        T=T,
        f=f,
        g=g,
        n=n,
        l=l,
        d=d,
        nu=nu,
    )


@lru_cache(None)
def torus(j, n, q, X, nu):
    return rectangle(j, n, q, X, nu == 2)


def certificate(l, d, n, q, X, nu=2, bits=220, negative=False, tight=True):
    if l < 3 or d < 0 or n < 3 or nu not in (1, 2):
        raise ValueError("sizes")
    m = l + 2 * d + 1
    z, mag = zip(*(torus(j, n, q, X, nu) for j in range(l, m + 1)))

    def cap(i, r):
        k = l + i
        a = z[i] ** (k + 1) / z[i + 1] ** k - 1
        if a < 0:
            raise ArithmeticError("trace ratio")
        return a / (1 + k * (1 - r))

    R = X**nu
    y = cap(2 * d, R)
    r = min(R, upper_root(y, m - 1, 60)) if 0 < y < 1 else R
    h = cap(0, r)
    B2 = None
    if tight:
        r, h0, B2 = refined(z, l, d, r)
        h = min(h, h0, cap(0, r))
    v = 2 * n * R**l / (1 + R**l)
    if v < 1:
        h = min(h, v / (1 - v))
    P = [
        (I(*ln_bounds(t, bits + 20)) / (nu * n * k)).round(bits)
        for k, t in enumerate(z, l)
    ]
    M = [I(t).round(bits) for t in mag]
    a = certificate_values(l, d, n, nu, X, P, M, r, h, B2=B2)
    a["p"] = a["P"] + I(*ln_bounds(1 / (q * q * X), bits)) / 2
    if negative:
        a["M"] = -a["M"]
    return a


def check(a, Y, X, table=None):
    b = enclose(Y, X, table=table) if table else enclose(Y, X)
    for key in ("P", "M"):
        assert a[key].l <= b[key][1] and a[key].h >= b[key][0], key


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("l", type=int)
    ap.add_argument("d", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("q", type=F)
    ap.add_argument("X", type=F)
    ap.add_argument("--axis", action="store_true")
    ap.add_argument("--negative", action="store_true")
    ap.add_argument("--bits", type=int, default=220)
    ap.add_argument("--places", type=int, default=35)
    opt = ap.parse_args()
    a = certificate(
        opt.l, opt.d, opt.n, opt.q, opt.X, 1 if opt.axis else 2, opt.bits, opt.negative
    )
    print("max width", opt.l + 2 * opt.d + 1, "r, h, alpha, T")
    print(*[float(a[k]) for k in ("r", "h", "alpha", "T")])
    for k in ("p", "M"):
        print(k, a[k].text(opt.places), "width", float(a[k].h - a[k].l))
