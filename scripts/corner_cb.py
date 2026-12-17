"""Local matrix trials for the cb-norm formula.
Floating point is used to propose A and a test vector. The final one-sided
bound uses rational arithmetic, an exact positivity test and log intervals.
"""

from fractions import Fraction as F

import numpy as np
from corner_perron import trial, row, floats
from intervals import ln_bounds


def matrices(A, q, r, X):
    E = sum(np.kron(a, a.conj()) for a in A)
    B = np.zeros((2 * E.shape[0], 2 * E.shape[1]), dtype=E.dtype)
    for v, z in [((1, 0), 1), ((q, r), X)]:
        M = v[0] * A[0] + v[1] * A[1]
        B += z * np.kron(np.outer(v, v), np.kron(M, M.conj()))
    return E, B


def balanced(T, C):
    """Input left isometric except for the last site, physical index [2,1]."""
    if len(T) != len(C):
        raise ValueError("length")
    # Keep a square root of the right Gram matrix by QR. Forming the
    # Gram matrix directly loses small singular directions at larger D.
    cores = [a[:, :, 0, :] for a in floats(C)]
    i = len(cores) // 2
    R = np.ones((1, 1))
    for a in cores[:i:-1]:
        z = (a @ R).reshape(a.shape[0], -1)
        R = np.linalg.qr(z.T, mode="r").T
    center = cores[i] @ R
    l, _, r = center.shape
    U, S, _ = np.linalg.svd(center.reshape(l, 2 * r), full_matrices=False)
    _, Y, Vt = np.linalg.svd(center.reshape(2 * l, r), full_matrices=False)
    scale = np.sqrt(np.maximum(S[:, None] * Y[None, :], 1e-64))
    return (U.T @ center.transpose(1, 0, 2) @ Vt.T) / scale


def seed(L, D, iters, q, r, X):
    T = row(L, q, r, X)
    return balanced(T, trial(T, D, iters))


def positive(M):
    """Sylvester test by symmetric fraction-free elimination."""
    A = M.copy()
    n = len(A)
    prev = 1
    for i in range(n):
        p = A[i, i]
        if p <= 0:
            return False
        if i + 1 < n:
            C = A[i + 1 :, i + 1 :]
            C[:] = (p * C - np.outer(A[i + 1 :, i], A[i, i + 1 :])) // prev
        prev = p
    return True


def upper_E(A, bits, steps=90, witness=None):
    """If E^* E maps P>0 below zP, then norm(E)^2 <= z.
    A is an integer array, E corresponds to A/2^bits.
    """
    S = 1 << bits
    G = 1 << 172
    D = A.shape[-1]
    P = np.eye(D, dtype=object) * G

    def apply(P):
        Y = sum(a @ P @ a.T for a in A)
        return sum(a.T @ Y @ a for a in A)

    den = S**4
    for _ in range(steps):
        Q = apply(P)
        scale = max(abs(t) for t in Q.flat)
        if not scale:
            raise ArithmeticError("empty trial")
        P = (Q * G + scale // 2) // scale
    if not positive(P):
        raise ArithmeticError("singular positive witness")
    Q = apply(P)
    ratio = F(sum((P * Q).flat), sum((P * P).flat) * den)
    unit = 1 << 104
    k = 1 + (ratio * unit) // 1
    step = 1
    for _ in range(110):
        if positive(k * den * P - unit * Q):
            if witness is not None:
                witness["P"] = P.tolist()
                witness["z_E"] = [k, unit]
            return F(k, unit)
        k += step
        step *= 2
    raise ArithmeticError("matrix inequality failed")


def lower(A, q, r, X, bits=50, witness=None):
    """Certified log(squared norm ratio)/2 plus ground term."""
    if not (q * q + r * r == 1 and 0 < q < 1 and 0 < r < 1 and 0 < X < 1):
        raise ValueError("parameters")
    S = 1 << bits
    W = np.frompyfunc(lambda x: int(round(float(x) * S)), 1, 1)(A)
    e2 = upper_E(W, bits, witness=witness)
    _, B = matrices(np.asarray(W, dtype=float) / S, float(q), float(r), float(X))
    V = np.linalg.svd(B, full_matrices=False)[2][0]
    z = np.frompyfunc(lambda t: int(round(float(t) * S)), 1, 1)(V)
    if witness is not None:
        witness.update(
            q=str(q),
            r=str(r),
            X=str(X),
            D=A.shape[-1],
            S=S,
            W=W.tolist(),
            test=z.tolist(),
        )
    # The only use of V is to supply a nonzero test vector z.
    R = np.frompyfunc(lambda x: F(x, S), 1, 1)(W)
    _, B0 = matrices(R, q, r, X)
    y = B0 @ z
    b2 = F(y @ y, z @ z)
    if b2 <= 0:
        raise ArithmeticError("empty output")
    return ln_bounds(b2 / (e2 * q * q * X), 116)[0] / 2, W
