"""Standard-library-only verification of local lower bounds in corner_trials.json.
No matrix optimization, NumPy, eigenvalue or SVD routine is required here.
"""

import json
from pathlib import Path
from fractions import Fraction as F
from intervals import ln_bounds


def scale(A, z):
    return [[z * x for x in row] for row in A]


def plus(A, B):
    return [
        [x + y for x, y in zip(a, b, strict=True)] for a, b in zip(A, B, strict=True)
    ]


def mul(A, B):
    return [
        [sum(x * y for x, y in zip(a, b, strict=True)) for b in zip(*B, strict=True)]
        for a in A
    ]


def trans(A):
    return list(map(list, zip(*A, strict=True)))


def sandwich(A, B):
    return mul(mul(A, B), trans(A))


def pd(A):
    """Positive definiteness by exact Schur complements."""
    if A != trans(A):
        return False
    while A:
        if A[0][0] <= 0:
            return False
        h = A[0]
        A = [
            [x - F(row[0] * y, h[0]) for x, y in zip(row[1:], h[1:], strict=True)]
            for row in A[1:]
        ]
    return True


def trial_poly(w):
    q, r, X = map(F, (w["q"], w["r"], w["X"]))
    m, n = w["z_E"]
    S, D = w["S"], w["D"]
    A, B = w["W"]
    t = w["test"]
    P = w["P"]
    if not (
        q * q + r * r == 1
        and 0 < q < 1
        and 0 < r < 1
        and 0 < X < 1
        and min(S, D, m, n) > 0
    ):
        raise ArithmeticError("input")
    if len(t) != 2 * D * D or not any(t):
        raise ArithmeticError("test vector")
    if any(len(M) != D or any(len(row) != D for row in M) for M in (A, B, P)):
        raise ArithmeticError("dimensions")
    if not pd(P):
        raise ArithmeticError("test matrix must be positive definite")
    C = plus(sandwich(A, P), sandwich(B, P))
    Q = plus(sandwich(trans(A), C), sandwich(trans(B), C))
    if not pd(plus(scale(P, m * S**4), scale(Q, -n))):
        raise ArithmeticError("failed upper bound on E")
    # Apply B(A) to two real D by D arrays without constructing a Kronecker matrix.
    U, V = (
        [[t[i * D * D + j * D + k] for k in range(D)] for j in range(D)]
        for i in range(2)
    )
    M = plus(scale(A, q), scale(B, r))
    Y = sandwich(A, U)
    R = sandwich(M, plus(scale(U, q), scale(V, r)))

    def dot(S1, S2):
        return sum(
            x * y
            for row, col in zip(S1, S2, strict=True)
            for x, y in zip(row, col, strict=True)
        )

    scale2 = F(n, m * S**4 * sum(x * x for x in t))
    return (dot(Y, Y) * scale2, q * dot(Y, R) * scale2, dot(R, R) * scale2)


def verify(w):
    q, X = F(w["q"]), F(w["X"])
    a, b, c = trial_poly(w)
    return ln_bounds((a + 2 * b * X + c * X * X) / (q * q * X), 116)[0] / 2


def witnesses():
    return json.loads(
        (Path(__file__).resolve().parents[1] / "data/corner_trials.json").read_text(
            encoding="utf8"
        )
    )
