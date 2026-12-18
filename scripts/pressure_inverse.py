"""Inverse equation of state 2*cosh(H)=1/r+sum D_n r^(2n-1).
r=exp(2K-p). Polynomial transform implemented with exact integer arithmetic.
No sign assumption on the coefficients is used by the analytic estimates.
"""

from fractions import Fraction as F
from pathlib import Path
import json
from math import comb, isqrt


def times(A, B):
    if not A or not B:
        return []
    C = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                C[i + j] += x * y
    return C


def add(A, B, s=1):
    C = list(A) + [0] * max(0, len(B) - len(A))
    for j, y in enumerate(B):
        C[j] += s * y
    return C


def divide(A, n):
    if not all(x % n == 0 for x in A):
        raise ArithmeticError("non-integral coefficient")
    return [x // n for x in A]


def evalpoly(A, x):
    v = 0
    for c in reversed(A):
        v = v * x + c
    return v


def series_table():
    return json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )["rows"]


def scaled(a):
    # a[j](Y)=Y^(2*j) * A[j](v), v=1/Y-1.
    out = [[0]]
    for j, row in enumerate(a[1:], 1):
        if any(row[2 * j + 1 :]):
            raise ValueError("degree")
        c = [0] * (2 * j + 1)
        for i, r in enumerate(row[: 2 * j + 1]):
            if r:
                for k in range(2 * j - i + 1):
                    c[k] += r * comb(2 * j - i, k)
        out.append(c)
    return out


def transform(a):
    # Returns B_n(v) such that D_n=[Y(1-Y)]^n B_n((1-Y)/Y).
    A = scaled(a)
    B = [[0]]
    for n in range(1, len(A)):
        h = 2 * n - 1
        z = [[1]]
        for j in range(1, n + 1):
            r = []
            for i in range(1, j + 1):
                r = add(r, times(A[i], z[j - i]))
            z.append(divide([h * c for c in r], j))
        raw = divide(add(times([1, 2, 1], z[-2]), z[-1], -1), h)
        if any(raw[:n]):
            raise ArithmeticError("missing hot-end cancellation")
        cap = n - (isqrt(4 * n - 5) + 1 if n >= 2 else 0)
        if any(raw[n + cap + 1 :]):
            raise ArithmeticError("missing cold-end cancellation")
        b = raw[n:]
        while b and not b[-1]:
            b.pop()
        B.append(b)
    return B


def coefficients(B, Y):
    Y = F(Y)
    if not 0 < Y < 1:
        raise ValueError("physical Y")
    u = 1 / Y - 1
    return [F(0)] + [
        (Y * (1 - Y)) ** n * evalpoly(row, u) for n, row in enumerate(B[1:], 1)
    ]


def direct(a):
    # Lagrange formula in a single field, no polynomial transformation.
    z = [F(0)]
    for n in range(1, len(a)):
        h = 2 * n - 1
        c = [F(1)]
        for k in range(1, n + 1):
            c.append(h * sum(a[j] * c[k - j] for j in range(1, k + 1)) / k)
        z.append((c[-2] - c[-1]) / h)
    return z


def reverse(d):
    # Solve for y=1/J: 1=y*(1+X)-sum D_n X^n y^(2n).
    # Compute all powers of y degree by degree, no implicit root at the origin.
    n = len(d) - 1
    S = [[F(1)] + [F(0)] * n for _ in range(2 * n + 1)]
    for j in range(1, n + 1):
        y = -S[1][j - 1] + sum(d[i] * S[2 * i][j - i] for i in range(1, j + 1))
        S[1][j] = y
        for i in range(2, 2 * (n - j) + 1):
            S[i][j] = sum(S[1][k] * S[i - 1][j - k] for k in range(j + 1))
    a = [F(0)]
    for j in range(1, n + 1):
        a.append(-j * S[1][j] - sum(a[i] * S[1][j - i] for i in range(1, j)))
    return a


def load_table(path=None):
    p = (
        Path(path)
        if path
        else (Path(__file__).resolve().parents[1] / "data" / "inverse46.json")
    )
    return json.loads(p.read_text(encoding="utf8"))["B"]


if __name__ == "__main__":
    from argparse import ArgumentParser

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--save", type=Path)
    pa.add_argument("--check", action="store_true")
    args = pa.parse_args()
    a = series_table()
    B = transform(a)
    print(
        "orders",
        len(B) - 1,
        "stored integers",
        sum(map(len, B[1:])),
        "negative",
        sum(c < 0 for r in B[1:] for c in r),
        "last leading",
        B[-1][0],
    )
    if args.check:
        if B != load_table():
            raise ArithmeticError("mismatch in inverse polynomials")
        for Y in [F(1, 4), F(9, 25), F(81, 100)]:
            c = [F(0)] + [evalpoly(r, Y) for r in a[1:]]
            d = coefficients(B, Y)
            if d != direct(c) or reverse(d) != c:
                raise ArithmeticError("inverse transform")
            print("forward and reverse", Y, "matched", len(c) - 1)
    if args.save:
        args.save.write_text(
            json.dumps(
                dict(variable="v=(1-Y)/Y", quantity="D_n=(Y*(1-Y))^n * B[n](v)", B=B),
                indent=1,
            )
            + "\n",
            encoding="utf8",
        )
