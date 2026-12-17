"""Exact Markov bounds for the pressure increment and magnetization.
Read the probabilities of cos^2(theta) from the inverse polynomial table.
The upper endpoint b is supplied by a verified path certificate or by 1.
"""

from fractions import Fraction as F
from math import comb, lcm
from functools import lru_cache
from pathlib import Path
import json
from intervals import ln_bounds, decimal
from inverse_zero import zero_field
from matching_moments import moments, nonpositive_pivot
from walk_gap import read_cert
from pressure_inverse import times, evalpoly


def integer_rows(a):
    b = lcm(*(v.denominator for v in a))
    return [v.numerator * (b // v.denominator) for v in a], b


def check_interior(a, b):
    """Exact tests excluding a support determined by the truncated moments alone."""
    n = len(a) - 1
    if n < 1 or a[0] != 1 or not 0 < b <= 1:
        raise ValueError("invalid moments or support")
    r = n // 2
    if n % 2:
        pairs = [(r + 1, [0, 1]), (r + 1, [b, -1])]
    else:
        pairs = [(r + 1, [1]), (r, [0, b, -1])]
    for size, f in pairs:
        h = [sum(z * a[i + j] for j, z in enumerate(f)) for i in range(2 * size - 1)]
        v, _ = integer_rows(h)
        if nonpositive_pivot([v[j : j + size] for j in range(size)]) is not None:
            raise ArithmeticError("boundary data or inconsistent support")


def monic(a, d):
    if d == 0:
        return [F(1)]
    z, _ = integer_rows(a)
    A = [z[j : j + d + 1] for j in range(d)]
    old = 1
    for k in range(d):
        p = A[k][k]
        if p == 0:
            raise ArithmeticError("degenerate pencil")
        for i in range(k + 1, d):
            for j in range(k + 1, d + 1):
                r, v = divmod(A[i][j] * p - A[i][k] * A[k][j], old)
                if v:
                    raise ArithmeticError("inexact pivot")
                A[i][j] = r
        old = p
    y = [F(0)] * d + [F(1)]
    for i in range(d - 1, -1, -1):
        y[i] = -sum(A[i][j] * y[j] for j in range(i + 1, d + 1)) / A[i][i]
    return y


def rule(a, b, upper):
    # Requires interior data as tested by check_interior.
    a = list(map(F, a))
    b = F(b)
    # Monic polynomial for fixed nodes times monic orthogonal polynomial.
    n = len(a) - 1
    if n % 2:
        f = [F(0), -b, F(1)] if upper else [F(1)]
    else:
        f = [-b, F(1)] if upper else [F(0), F(1)]
    d = (n + 2 - len(f)) // 2
    h = [sum(z * a[i + j] for j, z in enumerate(f)) for i in range(2 * d)]
    Q = times(f, monic(h, d))[::-1]
    r = times(Q, a)
    m = len(Q) - 1
    if any(r[m : n + 1]):
        raise ArithmeticError("lost a moment")
    return r[:m], Q


def value(R, x):
    p, q = R
    return evalpoly(p, x) / evalpoly(q, x)


def shift(a, s, h):
    # Coefficients after x=s+h*z.
    z = [F(0)] * len(a)
    for i, c in enumerate(a):
        for j in range(i + 1):
            z[j] += c * comb(i, j) * s ** (i - j) * h**j
    return z


def integral_part(R, s, h, b, bits):
    # Integrate H=(F-1)/x on [s,s+h]. All arithmetic is rational.
    P, Q = R
    T = [(P[i + 1] if i + 1 < len(P) else 0) - Q[i + 1] for i in range(len(Q) - 1)]
    p = [h * c for c in shift(T, s, h)]
    q = shift(Q, s, h)
    c = sum(q)
    if not 0 < c <= q[0]:
        raise ArithmeticError("denominator")
    v = h * b / (1 - s * b)
    if not 0 < v <= F(1, 2):
        raise ArithmeticError("subdivision")
    L = bits + 4
    unit = 1 << (
        bits
        + L.bit_length()
        + 5
        + (q[0] / c).numerator.bit_length()
        - (q[0] / c).denominator.bit_length()
    )
    coeff, _ = integer_rows(q + p)
    q0 = coeff[0]
    a = coeff[: len(q)]
    d = coeff[len(q) :]
    y = []
    tot = 0
    for i in range(L):
        t = unit * (d[i] if i < len(d) else 0) - sum(
            a[j] * y[i - j] for j in range(1, min(i, len(a) - 1) + 1)
        )
        k = t // q0
        y.append(k)
        tot += k // (i + 1)
    lo = F(tot, unit)
    # Coefficients of q(0)/q(z) are nonnegative. Each recurrence residual
    # lies in [0,q(0)/unit), even though the denominator coefficients alternate.
    hi = lo + (L + 1) * (1 + q[0] / c) / unit + F(1, 2**L)
    unit = 1 << (bits + 5)
    return F(lo * unit // 1, unit), -F(-hi * unit // 1, unit)


def integral(R, l, r, b, bits=172):
    l, r, b = map(F, (l, r, b))
    if bits < 1 or not 0 < b <= 1 or not 0 <= l <= r <= 1 or r * b >= 1:
        raise ValueError("outside integration domain")
    lo = hi = F(0)
    while l < r:
        h = min(r - l, (1 - l * b) / (2 * b))
        u, v = integral_part(R, l, h, b, bits)
        lo += u
        hi += v
        l += h
    return lo, hi


@lru_cache(1)
def path_bounds():
    return read_cert(
        json.loads(
            (Path(__file__).resolve().parents[1] / "data" / "walk_gap.json").read_text(
                "utf8"
            )
        )
    )


class Spectral:
    """Custom b or table values require an independent proof of support or moments."""

    def __init__(self, q, n=46, b=None, table=None):
        self.q = q = F(q)
        self.n = n
        if not 0 < q < 1:
            raise ValueError("q must lie between zero and one")
        if b is None:
            b = path_bounds().get(q, F(1))
        self.b = b = F(b)
        if not 0 < b <= 1:
            raise ValueError("b")
        a = moments(q, n, table)
        check_interior(a, b)
        self.lo, self.hi = [rule(a, b, up) for up in (False, True)]
        if evalpoly(self.lo[1], 1) <= 0 or (b < 1 and evalpoly(self.hi[1], 1) <= 0):
            raise ArithmeticError("invalid denominator")
        # The two rules match moments through n, so their difference is
        # exactly k*x^(n+1) divided by their two denominators.
        X = times(self.hi[0], self.lo[1])
        Y = times(self.lo[0], self.hi[1])
        if X[:-1] != Y[:-1] or len(X) != n + 2 or X[-1] <= Y[-1]:
            raise ArithmeticError("quadrature gap")
        self.k = X[-1] - Y[-1]

    def relative(self, x=F(1)):
        x = F(x)
        if not 0 <= x <= 1 or self.b * x >= 1:
            raise ValueError("outside resolvent domain")
        return (
            self.k
            * x ** (self.n + 1)
            / (evalpoly(self.hi[1], x) * evalpoly(self.lo[0], x))
        )

    def solve(self, y, bits=165):
        if bits < 1:
            raise ValueError("invalid precision")
        y = F(y)
        if not 0 < y <= 1 or (self.b == 1 and y == 1):
            raise ValueError("positive h required when b=1")
        x = 4 * y * y / (1 + y * y) ** 2
        m = (1 - y * y) / (1 + y * y)
        l, u = value(self.lo, x), value(self.hi, x)
        if u < l or l < 1:
            raise ArithmeticError("magnetization interval")
        if y == 1:
            return {"chi": (l, u)}
        # For small fields, automatically retain absolute precision below h^2.
        precision = (
            bits
            + (1 / (1 - x)).numerator.bit_length()
            - (1 / (1 - x)).denominator.bit_length()
            + 3
        )
        ml, mh = m * l, min(F(1), m * u)
        if ml > mh:
            raise ArithmeticError("empty magnetization interval")
        ans = {"M": (ml, mh)}
        jl, jh = zero_field(self.q**2, 8192, bits + 20)
        pl = ln_bounds(jl / self.q, bits)[0]
        ph = ln_bounds(jh / self.q, bits)[1]
        # At large fields the strong-field integral is much tighter than the
        # one anchored at h=0. Keep both enclosures where they are available.
        start, end = ln_bounds((1 + y * y) / (self.q * y), bits)
        L = start - integral(self.hi, F(0), x, self.b, bits)[1] / 2
        U = end - integral(self.lo, F(0), x, self.b, bits)[0] / 2
        # Monotonicity and concavity (GHS) bound the integral from 0 to h.
        hl, hh = ln_bounds(1 / y, precision)
        dl = max(hl * ml / 2, L - ph)
        dh = min(hh * mh, U - pl)
        if self.b < 1:
            start, end = ln_bounds(1 / x, precision)
            dl = max(dl, (start + integral(self.lo, x, F(1), self.b, precision)[0]) / 2)
            dh = min(dh, (end + integral(self.hi, x, F(1), self.b, precision)[1]) / 2)
        if dl > dh or max(L, pl + dl) > min(U, ph + dh):
            raise ArithmeticError("empty pressure interval")
        ans["dp"] = (dl, dh)
        ans["p"] = (max(L, pl + dl), min(U, ph + dh))
        return ans


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(9, 10))
    p.add_argument("--n", type=int, default=46)
    p.add_argument("--y", type=F, default=F(999999, 1000000))
    p.add_argument("--places", type=int, default=46)
    p.add_argument("--tree", action="store_true")
    args = p.parse_args()
    b = None
    if not 0 < args.q < 1 or args.places < 0:
        p.error("need 0 < q < 1 and nonnegative places")
    if args.tree:
        from inverse_bounds import sine_gap_squared

        b = 1 - sine_gap_squared(args.q)
    S = Spectral(args.q, args.n, b)
    print("q", args.q, "support <=", decimal(S.b, 15, True))
    if S.b < 1:
        print("all-field ratio minus 1 <=", decimal(S.relative(), 53, True))
    for name, (lo, hi) in S.solve(args.y, max(165, args.places * 4 + 16)).items():
        print(
            name,
            decimal(lo, args.places, False),
            decimal(hi, args.places, True),
            "width",
            float(hi - lo),
        )
