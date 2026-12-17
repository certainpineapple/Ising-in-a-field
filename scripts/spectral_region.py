"""Sharp joint one-field region from finitely many Lee-Yang moments."""

from fractions import Fraction as Q
from math import comb, isqrt


class SingularBlock(ArithmeticError):
    """Use the existing enclosures if a moment block is singular."""


def schur(mom, weight, d):
    """Return v >= or <= A*u^2+B*u+C from the localized moment matrix."""
    a0 = weight[0]
    a1 = weight[1] if len(weight) > 1 else Q(0)
    a2 = weight[2] if len(weight) > 2 else Q(0)

    def entry(k):
        return sum(v * mom[k + i] for i, v in enumerate(weight))

    # Lower right principal submatrix, and the affine first column.
    B = [[entry(i + j) for j in range(1, d + 1)] for i in range(1, d + 1)]
    col = [[a0 if j == 1 else Q(0), entry(j)] for j in range(1, d + 1)]
    A, b, c = Q(0), -a1, -a2 * mom[2]
    for j in range(d):
        p = B[j][j]
        if p == 0:
            raise SingularBlock("degenerate moment data")
        if p < 0:
            raise ArithmeticError("negative moment block")
        v, w = col[j]
        A += v * v / p
        b += 2 * v * w / p
        c += w * w / p
        for i in range(j + 1, d):
            s = B[i][j] / p
            col[i][0] -= s * v
            col[i][1] -= s * w
            for k in range(i, d):
                B[i][k] -= s * B[j][k]
                B[k][i] = B[i][k]
    return A / a0, b / a0, c / a0


def quadratic(co, u):
    a, b, c = co
    return (a * u + b) * u + c


def sharp(d, t, bound=Q(1)):
    """Return F=M/t, chi intervals and lower/upper v parabolas.

    Exact rational input, 0<t<1.  Nondegenerate moment data are assumed.
    """
    t, bound = Q(t), Q(bound)
    if not 0 < t < 1 or not 0 < bound <= 1 or not d or d[0] != 1:
        raise ValueError("moments, t or support")
    n = len(d) - 1
    x = 1 - t * t
    a = 1 - x * bound
    A = [Q(d[j]) * Q(comb(2 * j, j), 4**j) for j in range(n + 1)]
    mom = [Q(0), Q(0)]
    for j in range(n + 1):
        mom.append(sum(comb(j, k) * (-x) ** k * A[k] for k in range(j + 1)))
    k = (n + 2) // 2
    if n % 2:
        lo = schur(mom, (Q(1), -Q(1)), k)
        hi = schur(mom, (-a, Q(1)), k)
    else:
        lo = schur(mom, (Q(1),), k)
        hi = schur(mom, (-a, 1 + a, -Q(1)), k - 1)
    A, B, C = (u - v for u, v in zip(lo, hi))
    w = B * B - 4 * A * C
    if w < 0 or A <= 0:
        raise ArithmeticError("inconsistent moment data")
    # With rational inputs the endpoints are rational (principal quadratures).
    r = Q(isqrt(w.numerator), isqrt(w.denominator))
    if r * r != w:
        raise ArithmeticError("non-square endpoint discriminant")
    l, h = (-B - r) / (2 * A), (-B + r) / (2 * A)
    if not 1 <= l <= h <= 1 / a:
        raise ArithmeticError("inconsistent magnetization")

    def edge(co, minimum):
        a0, a1, _ = co
        val = lambda u: (2 - x) * u - 2 * t * t * quadratic(co, u)
        cand = [val(l), val(h)]
        if a0:
            star = ((2 - x) - 2 * t * t * a1) / (4 * t * t * a0)
            if l < star < h:
                cand.append(val(star))
        return (min if minimum else max)(cand)

    return (l, h), (edge(hi, True), edge(lo, False)), lo, hi


def tighten(data, d, q0, q1, X0, X1):
    if q0 <= 0 or q0 >= 1 or X0 <= 0:
        return data
    t0, t1 = (1 - X0) / (1 + X0), (1 - X1) / (1 + X1)
    x0, x1 = 1 - t0 * t0, 1 - t1 * t1
    try:
        (a, b), (l, h), _, _ = sharp(d, t0)
    except SingularBlock:
        return data
    # d_j changes by at most 4j dq. M/t increases in x and decreases in q.
    # chi increases in x, independently of the q variation.
    dq = q1 - q0
    dl = max(Q(1), a - 2 * x0 * dq / t0**3)
    dh = b + (x1 - x0) / (2 * t1**3)
    ml, mh = data["M"]
    data["M"] = max(ml, t1 * dl), min(mh, t0 * dh)
    delta = 4 * x0 * (1 + x0 / 2) * dq / t0**5
    cl, ch = data["chi"]
    data["chi"] = (
        max(cl, l - delta),
        min(ch, h + delta + (x1 - x0) * (1 + x1 / 2) / t1**5),
    )
    if any(a > b for a, b in data.values()):
        raise ArithmeticError("spectral intersection")
    return data
