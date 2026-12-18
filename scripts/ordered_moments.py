"""Explicit all-order separation of fixed-temperature moment data.

All proof tests are on integers or rational numbers. The only square root is
enclosed by integer square roots. q=exp(-2K), X=exp(-2|H|).
"""

from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache
from strip_bounds import decimal_end
from contour_area import lattice_counts

def contour_sums(x, h):
    y = 3 * x
    counts = dict(lattice_counts(h - 1))
    a = sum(x**k * c / 2 for k, c in counts.items()) + F(2, 3) * y**h / (1 - y)
    b = sum(x**k * c * k / 32 for k, c in counts.items()) + y**h * (h + y / (1 - y)) / (
        24 * (1 - y)
    )
    return a, b

def farey(x, N):
    """Adjacent rationals of denominator <= N enclosing x."""
    if x.denominator <= N:
        return x, x
    a, b, c, d = 0, 1, 1, 0
    u, v = x.numerator, x.denominator
    while True:
        m = u // v
        if b + m * d > N:
            break
        a, b, c, d = c, d, a + m * c, b + m * d
        u, v = v, u - m * v
    k = (N - b) // d
    return tuple(sorted((F(a + k * c, b + k * d), F(c, d))))

def nearby(Y, w, N, up):
    c = (2 * Y - 1) * w / (1 + w * w)
    h = 1 - 4 * c * c
    unit = 1 << 160
    q = F(isqrt((h.numerator * unit**2) // h.denominator), unit)
    p = (2 * c / (1 + q), 2 * c / (1 + q + F(1, unit)))
    return farey(sorted(p)[up], N)[up]



QMAX = F(2, 7)
LAMBDA = F(5, 16)


@lru_cache(None)
def sums(stop=200):
    if stop < 2:
        raise ValueError("insufficient cutoff")
    return contour_sums(LAMBDA, stop + 1)


def product(p, q):
    c = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            c[i + j] += a * b
    return c


def polynomial(extra=(), edge_order=3):
    """extra=( (X_i, multiplicity), ... ) to hold additional jets fixed."""
    if edge_order < 3:
        raise ValueError("need at least three endpoint zeros")
    r = [F(1)]
    for i in range(edge_order):
        r = product(r, [1, 0, -1])
    for a, k in extra:
        a = F(a)
        if not 0 < a < 1 or k < 1:
            raise ValueError("interior point and positive multiplicity required")
        for _ in range(k):
            r = product(r, [-a, 1])
    return tuple(r)


def euler(p):
    return tuple(j * v for j, v in enumerate(p))


def divide_one_minus(p):
    t = [p[0]]
    for c in p[1:]:
        t.append(t[-1] + c)
    if t.pop():
        raise ValueError("missing zero at X=1")
    return tuple(t)


def norm(p):
    return sum(map(abs, p))


def eval_poly(p, x):
    v = F(0)
    for c in reversed(p):
        v = v * x + c
    return v


def bound_constants(poly):
    r = poly
    a = []
    for j in range(4):
        t = r
        for _ in range(3 - j):
            t = divide_one_minus(t)
        a.append(norm(t))
        r = euler(r)

    def deriv(j):
        return sum(
            comb(j, k) * factorial(max(j - k - 1, 0)) * a[k] for k in range(j + 1)
        )

    return 2 * (norm(poly) + norm(euler(poly))), 8 * deriv(2), 16 * deriv(3)


def amplitude(q, poly):
    q = F(q)
    if not 0 < q <= QMAX:
        raise ValueError("requires 0<q<=2/7")
    return q**4 / max(bound_constants(poly))


def rho_upper(q, X, bits=44):
    """rho+rho^{-1}=2+d. Round the positive radical in the denominator down."""
    q, X = F(q), F(X)
    if not 0 < q < 1 or not 0 < X < 1:
        raise ValueError("invalid physical parameters")
    d = (1 - X) ** 2 / (4 * X * q * q * (1 - q * q))
    a = d * (4 + d)
    u = 1 << bits
    root = F(isqrt((a.numerator * u * u) // a.denominator), u)
    return 2 / (2 + d + root)


def widths(q, X, n, poly=None):
    """Lower widths of the moment class, upper widths from spectral interpolation."""
    q, X = F(q), F(X)
    if n < 1:
        raise ValueError("positive order required")
    if poly is None:
        poly = polynomial()
    eps = amplitude(q, poly)
    D = n + 1
    v, dv = eval_poly(poly, X), eval_poly(euler(poly), X)
    r = rho_upper(q, X) ** D
    if not v:
        raise ValueError("target value already supplied as data")
    return {
        "p": (2 * eps * X**D * abs(v) / D, 2 * r / (1 - r * r)),
        "m": (4 * eps * X**D * abs(v + dv / D), 4 * r / (1 + r) ** 2),
    }


def sufficient(q, X, n, poly=None):
    """Check a sufficient condition valid at this and every larger order."""
    q, X = F(q), F(X)
    if poly is None:
        poly = polynomial()
    e = amplitude(q, poly)
    D = n + 1
    v = abs(eval_poly(poly, X))
    w = abs(eval_poly(euler(poly), X))
    if not v:
        raise ValueError("target coincides with an input point")
    r = rho_upper(q, X)
    if r >= X:
        raise ValueError("increase precision for rho")
    if n < 1 or D * v < 2 * w or (D + 1) * r > D * X:
        return False
    # D>=2 means the pressure condition implies the M condition.
    return D * (r / X) ** D < e * v * (1 - r ** (2 * D))


def threshold(q, X, poly=None):
    """Bisection on a monotone sufficient condition. Not the optimal threshold."""
    a, b = 0, 1
    while not sufficient(q, X, b, poly):
        a, b = b, b * 2
    while b > a + 1:
        m = (a + b) // 2
        if sufficient(q, X, m, poly):
            b = m
        else:
            a = m
    return b


def log2_example():
    """K=H=log(2). Bracket the irrational disk parameter with rationals."""
    from four_anchors import both
    from two_temperatures import physical

    q, w = F(1, 4), F(1, 2)
    lower, upper = (nearby(q * q, w, 2**54, u) for u in (1, 0))
    if not physical(upper, w)[0] <= q * q <= physical(lower, w)[0]:
        raise ArithmeticError("bracketing failed")
    a, b = (both(v, w, 20, bits=135, terms=0, fixed=126) for v in (lower, upper))
    out = {}
    for i, k in enumerate(("p", "m")):
        lo, hi = a[i][0], b[i][1]
        if not 0 < hi - lo < widths(q, w * w, 20)[k][1]:
            raise ArithmeticError("insufficient precision")
        out[k] = lo, hi
    return out


if __name__ == "__main__":
    import sys

    a, b = sums()
    print("A,B", decimal_end(a, True, 10), decimal_end(b, True, 10))
    print("check", a < F(3, 32), b < F(29, 500), 1 + F(3, 32) == LAMBDA / QMAX)
    poly = polynomial()
    print("constants", bound_constants(poly))
    for q, X in (
        (F(1, 17), F(121, 289)),
        (F(1, 4), F(1, 4)),
        (QMAX, F(1, 2)),
        (QMAX, F(9, 10)),
        (QMAX, F(49, 50)),
    ):
        n = threshold(q, X, poly)
        print(
            "q X n",
            q,
            X,
            n,
            "ratio (spectral upper / fixed-K lower)",
            {k: float(u / l) for k, (l, u) in widths(q, X, n, poly).items()},
        )
    extra = polynomial(((F(1, 5), 2), (F(3, 8), 2)))
    print("with two extra fields", threshold(F(1, 4), F(1, 4), extra))
    for key, (lo, hi) in widths(F(1, 4), F(1, 4), 20).items():
        print("order 20", key, decimal_end(lo, False, 10), decimal_end(hi, True, 10))
    if "--evaluate" in sys.argv:
        for k, (lo, hi) in log2_example().items():
            print(
                k, decimal_end(lo, False, 34), decimal_end(hi, True, 34), float(hi - lo)
            )
