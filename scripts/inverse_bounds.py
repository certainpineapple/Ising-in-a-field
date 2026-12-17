"""Inverse equation of state with rational error bounds. Uses rational
q=exp(-2K), y=exp(-abs(H)). Generic tail + optional Yang-Lee gap refinement.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from intervals import ln_bounds, decimal
from inverse_zero import zero_field
from pressure_inverse import load_table, coefficients, reverse


def down(v, bits):
    return F((v * (1 << bits)) // 1, 1 << bits)


def up(v, bits):
    return -down(-v, bits)


def sqrt_down(x, bits):
    return F(isqrt((x.numerator << (2 * bits)) // x.denominator), 1 << bits)


def sine_gap_squared(q):
    t = (1 - q) / (1 + q)
    if t >= F(1, 3):
        return F(0)
    # u=tan(alpha), g=alpha-3*atan(t*u).
    v = (1 - 3 * t) / (t * (3 - t))
    return (
        v
        * (1 - 3 * t * t * v - 3 * t + t**3 * v) ** 2
        / ((1 + v) * (1 + t * t * v) ** 3)
    )


def cheb_max(a, g, depth=9):
    """Upper bound for sum a_i*T_i(x) on -1<=x<=1-2g
    by the Bernstein convex hull on dyadic subdivisions.
    """
    n = len(a) - 1
    if n < 1:
        return a[0]
    # Recurrence after x=-1+width*u.
    width = 2 * (1 - g)
    A = [F(1)]
    B = [F(-1), width]
    z = [a[0]] + [F(0)] * n
    for i in range(1, n + 1):
        for j, v in enumerate(B):
            z[j] += a[i] * v
        if i < n:
            C = [F(0)] * (i + 2)
            for j, v in enumerate(B):
                C[j] -= 2 * v
                C[j + 1] += 2 * width * v
            for j, v in enumerate(A):
                C[j] -= v
            A, B = B, C
    z = [v / comb(n, j) for j, v in enumerate(z)]
    unit = 1 << 110
    z = [
        -((-unit * sum(comb(i, j) * z[j] for j in range(i + 1))) // 1)
        for i in range(n + 1)
    ]

    def bound(c, d):
        h = max(c)
        if d == 0 or h == max(c[0], c[-1]):
            return h
        left, right = [c[0]], [c[-1]]
        while len(c) > 1:
            c = [(x + y + 1) // 2 for x, y in zip(c, c[1:])]
            left.append(c[0])
            right.append(c[-1])
        return max(bound(left, d - 1), bound(right[::-1], d - 1))

    return F(bound(z, depth), unit)


def exp_upper_neg(x, bits):
    if x >= 0:
        return F(1)
    term = s = F(1)
    for k in range(1, 70):
        term *= -x / k
        s += term
        if term < F(1, 1 << bits):
            break
    return up(1 / s, bits)


def circle_cap(a, r, g, Jlo, bits=140):
    # log |J(exp(i theta))|/J(1) for |theta| >= 2*gap.
    n = len(a) - 1
    w = [F(0)] + [c * r**j / j for j, c in enumerate(a[1:], 1)]
    top = cheb_max(w, g)
    err = r ** (n + 1) / ((n + 1) * (1 - r))
    cap = top + err - ln_bounds(r, bits)[0] / 2 - ln_bounds(Jlo, bits)[0]
    return exp_upper_neg(up(cap, bits), bits)


@lru_cache(32)
def setup(q, n=46, bits=140, refine=True, table=None, zero_terms=8192):
    q = F(q)
    if not 0 < q < 1:
        raise ValueError("0<q<1 required")
    Y = q * q
    jl, jh = zero_field(Y, zero_terms, bits + 16)
    B = load_table() if table is None else table
    if not 1 <= n < len(B):
        raise ValueError("order")
    d = coefficients(B[: n + 1], Y)
    # Intervals for d_j / J(1)^(2j-1), with either sign allowed.
    terms = []
    for j, c in enumerate(d[1:], 1):
        k = 2 * j - 1
        v, w = c / jl**k, c / jh**k
        terms.append((down(min(v, w), bits), up(max(v, w), bits)))
    rho = (2 * Y / (1 + Y**2)) ** 2
    g = sine_gap_squared(q)
    A = F(1)
    if g:
        v = 1 - rho * g
        V = 1 << (4 * bits)
        A = min(A, F(isqrt(isqrt((V * v) // 1)) + 1, 1 << bits))
        if refine:
            a = reverse(d)
            for r in (F(9, 10), F(23, 25)):
                A = min(A, circle_cap(a, r, g, jl, bits))
    return (jl, jh), tuple(terms), rho, g, A


def tails(t, n, rho, A):
    m = 2 * n + 1
    w = t * A
    E = 4 * F(1, 3) / rho * (F(1, m) + F(1, m + 2)) * t**m
    D = None
    if w < 1:
        a = 4 * w**m / (3 * (1 - w * w))
        E = min(E, a / m)
        D = a
        if t < 1:
            D = min(D, 16 * t**m / (3 * rho * (m + 4) * (1 - t * t)))
    return E, D


def partial(v, terms, delta, deriv=False, bits=164):
    """Outward rounding of positive powers and sums at a point."""
    lo = hi = F(0)
    unit = 1 << bits
    l = v * unit // 1
    h = -((-v * unit) // 1)
    q = l * l // unit
    r = -((-h * h) // unit)
    for j, (a, b) in enumerate(terms, 1):
        if delta:
            L, H = unit - h, unit - l
        else:
            L, H = l, h
        k = 2 * j - 1 if deriv else 1
        lo += k * a * (L if a >= 0 else H)
        hi += k * b * (H if b >= 0 else L)
        l = l * q // unit
        h = -((-h * r) // unit)
    return lo / unit, hi / unit


def bounds(q, y, n=46, bits=112, refine=True, table=None, zero_terms=8192):
    q, y = F(q), F(y)
    if not 0 < y <= 1 or bits < 32:
        raise ValueError()
    packed = None if table is None else tuple(tuple(row) for row in table)
    (jl, jh), terms, rho, g, A = setup(
        q, n, max(140, bits + 24), refine, packed, zero_terms
    )
    C = (1 - y) ** 2 / y
    base = ln_bounds(jl / q, bits)[0], ln_bounds(jh / q, bits)[1]
    tail0, tail1 = tails(F(1), n, rho, A)

    def objective(v):
        # Direct equation and the equation subtracted at zero field.
        E, _ = tails(v, n, rho, A)
        a, b = partial(v, terms, False, bits=max(164, bits + 24))
        L = jl / v + a - 2 - E
        U = jh / v + b - 2 + E
        a, b = partial(v, terms, True, bits=max(164, bits + 24))
        err = tail0 + E
        if tail1 is not None:
            err = min(err, (1 - v) * tail1)
        L = max(L, (1 - v) * jl / v - b - err)
        U = min(U, (1 - v) * jh / v - a + err)
        if L > U:
            raise ArithmeticError("inconsistent tail bounds")
        return L, U

    def derivative(l, h):
        _, D = tails(h, n, rho, A)
        if D is None:
            return None
        a, b = partial(l, terms, False, True, bits=max(164, bits + 24))
        c, d = partial(h, terms, False, True, bits=max(164, bits + 24))
        if all(u >= 0 for u, v in terms):
            return jl / h - d - D, jh / l - a + D
        err = (h - l) * sum(
            (2 * i - 1) ** 2 * max(abs(u), abs(v)) for i, (u, v) in enumerate(terms, 1)
        )
        return jl / h - b - err - D, jh / l - a + err + D

    result = {"cap": A, "tail": tail0, "J0": (jl, jh)}
    if y == 1:
        result["p"] = base
        result["dp"] = (F(0), F(0))
        result["v"] = (F(1), F(1))
        if g > 0 and A < 1:
            dl, dh = derivative(F(1), F(1))
            if dl > 0:
                result["chi"] = (2 / dh, 2 / dl)
        return result

    def bisect(lower):
        l, h = y, F(1)
        for _ in range(bits):
            v = (l + h) / 2
            a, b = objective(v)
            if a > C if lower else b >= C:
                l = v
            else:
                h = v
        return l if lower else h

    l, h = bisect(True), bisect(False)
    if h < l:
        raise ArithmeticError("empty root interval")
    result["v"] = l, h
    L, U = ln_bounds(1 / h, bits)[0], ln_bounds(1 / l, bits)[1]
    result["dp"] = L, U
    result["p"] = base[0] + L, base[1] + U
    ml, mh = (1 - y * y) / (1 + y * y), F(1)
    v = derivative(l, h)
    if v:
        a, b = v
        if b <= 0:
            raise ArithmeticError("inconsistent derivative")
        ml = max(ml, (1 / y - y) / b)
        if a > 0:
            mh = min(mh, (1 / y - y) / a)
    if ml > mh:
        raise ArithmeticError("empty magnetization interval")
    result["M"] = ml, mh
    return result


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(9, 10))
    p.add_argument("--y", type=F, default=F(999999, 1000000))
    p.add_argument("--n", type=int, default=46)
    p.add_argument("--places", type=int, default=27)
    p.add_argument("--plain", action="store_true")
    args = p.parse_args()
    z = bounds(args.q, args.y, args.n, refine=not args.plain)
    print(
        "q,y,n",
        args.q,
        args.y,
        args.n,
        "cap",
        float(z["cap"]),
        "tail",
        float(z["tail"]),
    )
    for k in ("p", "dp", "M", "chi"):
        if k in z:
            a, b = z[k]
            print(
                k,
                decimal(a, args.places, False),
                decimal(b, args.places, True),
                "width %.4g" % float(b - a),
            )
