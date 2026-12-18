"""Real-field pressure bounds from exterior powers in each momentum sector.
Exact rational moment calculation. Standard library only.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from strip_arithmetic import I, validate
from intervals import ln_bounds
from strip_arithmetic import pd


def radius(X, m, bits=128):
    """Upward bound on X**(4-2/(m+1))."""
    if m == 0:
        return X**2
    if m == 1:
        return X**3
    goal = X ** (4 * m + 2)
    lo, hi = 0, 1 << bits
    while hi - lo > 1:
        t = (hi + lo) // 2
        if t ** (m + 1) * goal.denominator >= goal.numerator << (bits * (m + 1)):
            hi = t
        else:
            lo = t
    return min(X**3, F(hi, 1 << bits))


def chebyshev(d, x):
    a, b = F(1), x
    for _ in range(d):
        a, b = b, 2 * x * b - a
    return a


def tail(X, n, j):
    return (1 + 2 * X ** (2 * j + 1)) ** n - 1


def deficit(X, n, l, d, bits=128):
    """Upper bound for lambda^2 / theta - 1 shared by all Y."""
    if not (0 < X < 1 and n >= 3 and l > 0 and d >= 0):
        raise ValueError("require n>=3, l>=1, d>=0, 0<X<1")
    T = [None] + [tail(X, n, j) for j in range(1, l + 1)]
    options = []
    for m in range(d + 1):
        b = radius(X, m, bits)
        gap = (X**2 / (1 - X**2)) * (X**4 / (1 - X**4)) ** (m - 1) if m else 1
        mult = (gap / chebyshev(d - m, 2 / b - 1)) ** 2
        for j in range(1, l + 1):
            options.append((T[j] * b ** (l - j) * mult, m, j))
    return min(options)


def steps(n, X, Y):
    """Diagonal half steps with transverse cycle. Return integer kernel and scale."""
    a, b = Y.numerator, Y.denominator
    p, q = X.numerator, X.denominator
    size = 1 << n
    D = q * b * b

    def advance(vec):
        out = [0] * size
        for first in (0, 1):
            z = [v if i & 1 == first else 0 for i, v in enumerate(vec)]
            for pos in range(n):
                jump = 1 << pos
                for low in range(0, size, 2 * jump):
                    for i in range(low, low + jump):
                        j = i + jump
                        u, v = z[i], z[j]
                        other = ((i >> (pos + 1)) & 1) if pos + 1 < n else first
                        z[i] = D * (u + v)
                        z[j] = p * (b if other else a) * (a * u + b * v)
            out = [x + y for x, y in zip(out, z)]
        return out

    return advance, D**n


def samples(n, w, X, Y):
    advance, D = steps(n, X, Y)
    z = [1] + [0] * ((1 << n) - 1)
    vals = [1]
    for j in range(w):
        z = advance(advance(z))
        vals.append(z[0])
    return vals, D**2


def ritz(vals, D, l, d, bits, cap):
    """Enclose max Rayleigh quotient of two Hankel matrices on their support."""
    if len(vals) <= l + 2 * d + 1:
        raise ValueError("missing moments")
    while d and not pd(
        [[F(vals[l + i + j]) for j in range(d + 1)] for i in range(d + 1)]
    ):
        d -= 1
    a, b = vals[l], vals[l + 1]
    raw = F(b, a * D)
    if d == 0:
        return I(raw)
    s = 1 << bits
    lo = s
    hi = s + 1 + (s * cap.numerator) // cap.denominator
    while hi - lo > 1:
        t = (lo + hi) // 2
        H = [
            [
                F(t * b * vals[l + i + j] - s * a * vals[l + i + j + 1])
                for j in range(d + 1)
            ]
            for i in range(d + 1)
        ]
        if pd(H):
            hi = t
        else:
            lo = t
    return I(raw * F(lo, s), raw * F(hi, s))


def log_cap(X, L, bits=160):
    return ln_bounds(1 + X**L, bits)[1] / L


def certify(n, l, d, Y, X, bits=160):
    validate(Y, X, bits)
    err, m, J = deficit(X, n, l, d, bits)
    vals, D = samples(n, l + 2 * d + 1, X, Y)
    theta = ritz(vals, D, l, d, bits, tail(X, n, l))
    cyl = I(
        ln_bounds(theta.l, bits)[0],
        ln_bounds(theta.h, bits)[1] + ln_bounds(1 + err, bits)[1],
    ) / (2 * n)
    correction = log_cap(X, 2 * n, bits)
    off = I(*ln_bounds(1 / (Y * X), bits)) / 2
    plane = I(max(F(0), cyl.l - correction), cyl.h)
    return dict(
        cylinder=cyl.round(bits),
        P=plane.round(bits),
        p=(plane + off).round(bits),
        theta=theta.round(bits),
        delta=err,
        m=m,
        J=J,
    )


def chars(n, h):
    """Multiplicity of each number of occupied sites in the h-th sector."""
    from math import gcd

    def mobius(q):
        z = 1
        i = 2
        while i * i <= q:
            if q % i == 0:
                q //= i
                z = -z
                if q % i == 0:
                    return 0
            i += 1
        return -z if q > 1 else z

    a = [0] * (n + 1)
    for q in range(1, n + 1):
        if n % q:
            continue
        c = sum(
            d * mobius(q // d) for d in range(1, gcd(q, h) + 1) if gcd(q, h) % d == 0
        )
        for j in range(n // q + 1):
            a[j * q] += c * comb(n // q, j)
    if any(i < 0 or i % n for i in a):
        raise ArithmeticError("cyclic dimension")
    return [i // n for i in a]


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for name in ("n", "l", "d"):
        ap.add_argument(name, type=int)
    for name in ("Y", "X"):
        ap.add_argument(name, type=F)
    ap.add_argument("--bits", type=int, default=160)
    ap.add_argument("--places", type=int, default=25)
    a = ap.parse_args()
    r = certify(a.n, a.l, a.d, a.Y, a.X, a.bits)
    print("m", r["m"], "J", r["J"], "relative bound", float(r["delta"]))
    for t in ("p", "P", "cylinder", "theta"):
        x = r[t]
        print(t, x.text(a.places), "width", float(x.h - x.l))
