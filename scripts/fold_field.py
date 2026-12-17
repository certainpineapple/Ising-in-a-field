"""One polynomial for the three field observables.

Inputs are intervals for d_j in the majority expansion. The map to ordinary
field coefficients and all bounds below use only rational arithmetic.
"""

from fractions import Fraction as Q
from math import comb


def field_coefficients(low_d, high_d):
    """a_j = -[X^j]M/2, by substituting x=4X/(1+X)^2."""
    out = [(Q(0), Q(0))]
    for j in range(1, len(low_d)):
        lo = hi = Q(0)
        for n in range(j + 1):
            c = -Q(
                (-1) ** (j - n)
                * comb(2 * n, n)
                * (comb(j + n, 2 * n) + comb(j + n - 1, 2 * n)),
                2,
            )
            a, b = c * low_d[n], c * high_d[n]
            lo += min(a, b)
            hi += max(a, b)
        out.append((max(-Q(1), lo), min(Q(1), hi)))
    if any(l > h for l, h in out):
        raise ArithmeticError("trigonometric moments")
    return out


def add_term(acc, coef, powers, factor):
    l, h = coef
    a, b = powers
    u = (factor * l * a, factor * l * b, factor * h * a, factor * h * b)
    return acc[0] + min(u), acc[1] + max(u)


def folded(coefs, X0, X1):
    """Intervals for p_m-2K-h, M_m and chi_m (without the remainder)."""
    m = len(coefs)
    xs = [(X0**k, X1**k) for k in range(2 * m + 1)]
    a, b = xs[2 * m]
    P = a / (4 * m), b / (4 * m)
    M = 1 - b, 1 - a
    C = 4 * m * a, 4 * m * b
    for j in range(1, m):
        for k, sign in ((j, 1), (2 * m - j, -1)):
            P = add_term(P, coefs[j], xs[k], Q(sign, k))
            M = add_term(M, coefs[j], xs[k], -2 * sign)
            C = add_term(C, coefs[j], xs[k], 4 * k * sign)
    return P, M, C


def intersect(a, b):
    lo, hi = max(a[0], b[0]), min(a[1], b[1])
    if lo > hi:
        raise ArithmeticError("folded bound")
    return lo, hi


def enforce(data, low_d, high_d, Xs, ground):
    """Intersect positive-field enclosures with the folded polynomial estimates."""
    X0, X1 = Xs
    m = len(low_d)
    r = X1**m
    P, M, C = folded(field_coefficients(low_d, high_d), X0, X1)
    data["M"] = intersect(data["M"], (M[0] / (1 + r) ** 2, M[1] / (1 - r) ** 2))
    upper = data["M"][1]
    # tanh h <= h. The pressure estimate integrates from h to infinity.
    t = (1 - X1) / (1 + X1)
    s = 2 * X1 / (1 - X1**2)
    err_p = min(
        r / m + r * r / (4 * m),
        upper
        * (r / m * (1 + 1 / (2 * m * t)) + r * r / (4 * m) * (1 + 1 / (4 * m * t))),
    )
    data["p"] = intersect(
        data["p"], (ground[0] + P[0] - err_p, ground[1] + P[1] + err_p)
    )
    err_c = upper * ((2 * r + r * r) * 2 * s + 4 * m * r * (1 + r))
    data["chi"] = intersect(data["chi"], (C[0] - err_c, C[1] + err_c))
    return data
