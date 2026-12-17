"""Certificates for the entire high-field Fourier tail including two angular derivatives.
Find radii by a floating search, verify every condition in exact arithmetic.
"""

from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from contour_area import area_counts, lattice_counts
from intervals import decimal
from pathlib import Path
import json

D = F(1, 50)
E = 1 + 2 * D
if E != F(26, 25):
    raise ArithmeticError("unexpected exponent")
CUTOFF = 96
N = 47
GRID = 10000
KIND = (0, 1, 2, 3)


def geom(r, n):
    # Sum_{j>=n} (1,j,j^2,j^3) r^(-j).
    u = 1 / (r - 1)
    s = (1 + u) / r**n
    return (
        s,
        s * (n + u),
        s * (n * n + 2 * n * u + u * (1 + 2 * u)),
        s
        * (
            n**3 + 3 * n * n * u + 3 * n * u * (1 + 2 * u) + u * (1 + 6 * u + 6 * u * u)
        ),
    )


def shape(c, l):
    return [0] + [v // l for v in c[l][1:]]


def search(c, q, T, n=N):
    import numpy as np

    q, T = float(q), float(T)
    r = 1 + np.arange(1, 70001) / GRID
    z = r ** float(E) + 1.01e-7
    A = np.zeros_like(r)
    B = np.zeros_like(r)
    radii = []
    for l in range(4, max(c) + 1, 2):
        a = np.array(shape(c, l), dtype=float) * (T * q) ** l
        w = np.polynomial.polynomial.polyval(z, a)
        A += l * w
        B += np.polynomial.polynomial.polyval(z, a * np.arange(len(a)))
        ix = np.searchsorted(A, T - 1 - 1.0e-10)
        ix = min(ix, np.searchsorted(B, float(D / E) - 1.0e-10))
        if ix < 1:
            raise ArithmeticError("radii")
        A, B, r, z = A[:ix], B[:ix], r[:ix], z[:ix]
        loss = geom(r, n)[-1] * w[:ix]
        radii.append(int(loss.argmin()) + 1)
    return radii


def ceiling_power(r):
    if r <= 1:
        raise ValueError("radius must exceed unity")
    den = 10**7
    # Binary search avoids using a floating initializer in the verification.
    lo, hi = den, 2 * den
    target = den**25 * r.numerator**26
    scale = r.denominator**26
    while hi**25 * scale < target:
        hi *= 2
    while hi - lo > 1:
        v = (hi + lo) // 2
        if v**25 * scale < target:
            lo = v
        else:
            hi = v
    return F(hi, den)


def terms(c, l, z):
    # Horner summation by exact integer arithmetic.
    a, b = z.numerator, z.denominator
    u = v = 0
    p = 1
    h = shape(c, l)
    for i in range(len(h) - 1, 0, -1):
        u = u * a + p * h[i]
        v = v * a + i * p * h[i]
        p *= b
    return F(u * a, p), F(v * a, p)


def coarse(q, T, s, stop=240, square=False):
    # For l>CUTOFF, R_l=1+s/l. Replace R_l^(E*area) by (1-sE/16)^(-l).
    x = T * q / (1 - s * E / 16)
    if not 0 < x < F(1, 3) or s <= 0 or stop < CUTOFF:
        raise ValueError("coarse radius")
    A = B = F(0)
    S = [F(0)] * len(KIND)

    def weight(l, k):
        if not square:
            return factorial(k) * (1 + l / s) ** (k + 1)
        # Cauchy-Schwarz for the whole tail, with R_l^2 >= 1+2*s/l.
        # Use a dyadic overestimate of sqrt((2k)!/(1+(CUTOFF+1)/(2s))).
        from math import isqrt

        u = factorial(2 * k) / (1 + (CUTOFF + 1) / (2 * s))
        gain = F(isqrt((u.numerator << 192) // u.denominator) + 1, 1 << 96)
        return gain * (1 + l / (2 * s)) ** (k + 1)

    for l, m in lattice_counts(stop):
        v = m * x**l / 2
        A += v
        B += v * l / 16
        if l > CUTOFF:
            for i, k in enumerate(KIND):
                S[i] += E * v / l * weight(l, k)
    # Number of rooted non-backtracking walks <= 4*3^(l-1).
    h = stop + 1
    y = 3 * x
    v = F(2, 3) * y**h
    A += v / (1 - y)
    B += v * (h + y / (1 - y)) / (16 * (1 - y))
    if A > T - 1 or B > D / E:
        raise ArithmeticError("coarse sums")
    for i, k in enumerate(KIND):
        z = y * (1 + F(1, h)) ** k
        if z >= 1:
            raise ArithmeticError("coarse tail")
        S[i] += E * v / h * weight(h, k) / (1 - z)
    return S


def finite(c, q, T, radii, n=N, loss=geom):
    if len(radii) != CUTOFF // 2 - 1 or max(c) != CUTOFF:
        raise ValueError("cutoff")
    S = [F(0)] * len(KIND)
    unit = 1 << 150

    def up(x):
        return -F((-x * unit) // 1, unit)

    for l, t in enumerate(radii, 2):
        l *= 2
        if type(t) != int or t <= 0:
            raise ValueError("nonpositive radius")
        r = 1 + F(t, GRID)
        z = ceiling_power(r)
        A = B = F(0)
        for k in range(4, l + 1, 2):
            a, b = terms(c, k, z)
            w = up(a * (T * q) ** k)
            A += k * w
            B += up(b * (T * q) ** k)
        if A > T - 1 or B > D / E:
            raise ArithmeticError(("short sums", l, float(A), float(B)))
        for i, g in enumerate(loss(r, n)):
            S[i] += up(E * w * g)
    return S


def create():
    c = area_counts(CUTOFF)
    out = []
    for q, T, T2, s in [
        ("1/4", "21/20", "26/25", "73/100"),
        ("1/5", "103/100", "51/50", "73/100"),
        ("1/10", "101/100", "101/100", "73/100"),
    ]:
        out.append({"q": q, "T": T, "T2": T2, "s": s, "radii": search(c, F(q), F(T))})
    return out


def verify(rows, trace=False):
    c = area_counts(CUTOFF)
    out = {}
    for row in rows:
        q, T, T2, s = [F(row[k]) for k in ("q", "T", "T2", "s")]
        if q in out or not 0 < q < 1 or min(T, T2) <= 1:
            raise ValueError("parameters")
        a = finite(c, q, T, row["radii"])
        b = coarse(q, T2, s)
        out[q] = [x + y for x, y in zip(a, b)]
        if trace:
            print(q, "finite", *[float(x) for x in a])
            print("long", *[float(x) for x in b])
            print("sum", *[decimal(x, 30, True) for x in out[q]])
    return out


@lru_cache(None)
def bounds():
    return verify(
        json.loads(
            (
                Path(__file__).resolve().parents[1] / "data" / "contour_tail.json"
            ).read_text("utf8")
        )
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--save")
    p.add_argument(
        "--verify",
        default=str(
            (Path(__file__).resolve().parents[1] / "data" / "contour_tail.json")
        ),
    )
    a = p.parse_args()
    rows = create() if a.save else json.loads(Path(a.verify).read_text("utf8"))
    vals = verify(rows, True)
    if a.save:
        out = Path(a.save)
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_text(json.dumps(rows, indent=1) + "\n", encoding="utf8", newline="\n")
