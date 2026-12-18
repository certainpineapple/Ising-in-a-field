"""Solve the all-real inverse equation via the fixed-direction expansion."""

from fractions import Fraction as F
from math import isqrt
from intervals import decimal, ln_bounds
from rod_resum import series_bounds
from rod_field import disc_radius


def cubert_lower(C):
    if C <= 1:
        raise ValueError("C must exceed one")
    # Lower rational bound c > 1, c^3 <= C. Bisection on a relative scale.
    a, b = F(1), F(2)
    while b**3 <= C:
        a, b = b, 2 * b
    while b - a > (a - 1) / 64:
        m = (a + b) / 2
        if m**3 <= C:
            a = m
        else:
            b = m
    return a


def params(X, Y, simple=True):
    d, x0 = disc_radius(X)
    x1 = (X + x0) / 2
    eta = Y / (1 - Y)
    rmax = X * (1 - Y)
    # When possible, bound T on the whole initial bracket without J.
    G = x1 / ((1 + x1) ** 2 * rmax)
    if simple and G > 1 + eta:
        E = (G - 1 + eta) / 2
        return d, x1, E, (1 + E) / G, (1 + X) ** 2
    C = x1 * (1 + X) ** 2 / (X * (1 + x1) ** 2)
    c = cubert_lower(C)
    return d, x1, c * eta, 1 / c, c


def sqrt_interval(v, bits):
    if v <= 0:
        return F(0), F(0)
    d = 1 << bits
    a = isqrt(v.numerator * d * d // v.denominator)
    return F(a, d), F(a + 1, d)


def solve_root(n, X, Y, Z, bits=68, steps=70, simple=True):
    X, Y, Z = map(F, (X, Y, Z))
    if not (n >= 1 and bits >= 1 and steps >= 1 and all(0 < a < 1 for a in (X, Y, Z))):
        raise ValueError("input domain")
    d, x1, E, T, c = params(X, Y, simple)
    t1 = (1 - x1) / (1 + x1)
    hi = X * (1 - Y)
    lo = hi / (1 + X) ** 2
    scale = lo / (1 << bits)
    goal = (1 + X) ** 2 / X
    ml, mh = (1 - X) / (1 + X), F(1)
    for step in range(1, steps + 1):
        r = min(c * lo, (lo + hi) / 2)
        R = r / (1 - Y)
        (b0, b1), (a0, a1) = series_bounds(n, r, Y, Z, x1, E, d, T)
        b0 = max(F(0), b0)
        l = b0**2 / (R * goal)
        u = b1**2 / (R * goal)
        # z = B^2/(R*goal) satisfies d log z / d log r in [-1,-t1].
        rl, rh = lo, hi
        if l >= 1:
            rl = max(rl, r * l)
        elif l > 0:
            rl = max(rl, r * (1 - (1 - l) / (l * t1)))
        if u <= 1:
            rh = min(rh, r * u)
        elif u < 1 + t1:
            rh = min(rh, r / (1 - (u - 1) / t1))
        if not (0 < rl <= rh):
            raise ArithmeticError("empty root bracket")
        # M at trial r, then a bound transporting it to the requested field.
        drift = max(rh / r - 1, r / rl - 1, F(0)) / (2 * t1 * t1)
        if drift < 1:
            up = b1 - 2 * a0
            dn = b0 - 2 * a1
            if up <= 0:
                raise ArithmeticError("nonpositive derivative")
            v0 = sqrt_interval(b0 * b0 - 4 * R, bits)[0]
            ml = max(ml, v0 / up - drift)
            if dn > 0:
                v1 = sqrt_interval(b1 * b1 - 4 * R, bits)[1]
                mh = min(mh, v1 / dn + drift)
            if ml > mh:
                raise ArithmeticError("empty magnetization bracket")
        prev = lo, hi
        lo = max(lo, scale * (rl // scale))
        hi = min(hi, -scale * ((-rh) // scale))
        if (lo, hi) == prev or hi - lo <= 2 * scale or l <= 1 <= u:
            break
    a = Y * Z / (1 - Y) ** 2
    pl = -ln_bounds(a * hi**2, bits)[1] / 4
    ph = -ln_bounds(a * lo**2, bits)[0] / 4
    return step, dict(r=(lo, hi), p=(pl, ph), M=(ml, mh))


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--X", type=F, default=F(1, 128))
    p.add_argument("--Y", type=F, default=F(1, 64))
    p.add_argument("--Z", type=F)
    p.add_argument("--n", type=int, default=5)
    p.add_argument("--steps", type=int, default=70)
    p.add_argument("--general", action="store_true")
    a = p.parse_args()
    steps, result = solve_root(
        a.n, a.X, a.Y, a.Y if a.Z is None else a.Z, steps=a.steps, simple=not a.general
    )
    print("order", a.n, "steps", steps)
    for name, (lo, hi) in result.items():
        print(name, decimal(lo, 14, False), decimal(hi, 14, True))
