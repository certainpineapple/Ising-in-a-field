"""A posteriori Perron eigenvector test on an open strip.
Only the proposal uses floating point. The checker works on rational cores.
"""

from fractions import Fraction as F
import numpy as np
from corner_doubling import row, inner, floats, spin, root
from intervals import upper_root
from intervals import row_transfer, ln_bounds
from intervals import I


def short_trace(L, n, q, X):
    """Trace T_L^n from a transverse transfer with two external plus columns."""
    if n < 2 or L < 1:
        raise ValueError("strip dimensions")
    f, _, den = row_transfer(n, q, X)
    v = [1] + [0] * ((1 << n) - 1)
    for _ in range(L):
        v = f(v)
    a, b = q.numerator, q.denominator
    return F(
        sum(t * a ** i.bit_count() * b ** (n - i.bit_count()) for i, t in enumerate(v)),
        b**n * den**L,
    )


def act_site(A, B):
    """Multiply an MPO by a column state, retaining a trivial physical axis."""
    z = sum(
        A[:, None, :, j, None, :, None] * B[None, :, None, j, :, None, :]
        for j in (0, 1)
    )
    return z.reshape(len(A) * len(B), 2, 1, A.shape[3] * B.shape[3])


def compress(B, D):
    for i in range(len(B) - 1, 0, -1):
        l, _, _, r = B[i].shape
        Q, R = np.linalg.qr(B[i].reshape(l, 2 * r).T, mode="reduced")
        B[i] = Q.T.reshape(-1, 2, 1, r)
        B[i - 1] = B[i - 1] @ R.T
    for i in range(len(B) - 1):
        l, _, _, r = B[i].shape
        U, s, Vt = np.linalg.svd(B[i].reshape(l * 2, r), full_matrices=False)
        k = min(D, len(s))
        B[i] = U[:, :k].reshape(l, 2, 1, k)
        b = B[i + 1]
        B[i + 1] = ((s[:k, None] * Vt[:k]) @ b.reshape(r, -1)).reshape(
            k, 2, 1, b.shape[3]
        )
    B[-1] /= np.linalg.norm(B[-1])
    return B


def trial(T, D, iters, prec=52):
    A = floats(T)
    B = [np.array([1.0, 0.0]).reshape(1, 2, 1, 1) for t in T]
    for _ in range(iters):
        B = compress([act_site(a, b) for a, b in zip(A, B)], D)
    d = 1 << prec
    f = np.frompyfunc(lambda x: int(round(d * x)), 1, 1)
    return [(f(b), d) for b in B]


def upper(z, n, bits):
    if z == 0:
        return F(0)
    if z < 0:
        raise ArithmeticError("negative trace difference")
    k = max(1, (z.numerator.bit_length() - z.denominator.bit_length()) // n + 2)
    return (1 << k) * upper_root(z / (1 << (k * n)), n, bits)


def check(T, B, q, r, X, n, bits):
    """Returns eigenvalue and center-spin intervals for the infinite strip."""
    L = len(T)
    if len(B) != L:
        raise ValueError("trial width")
    Y = [(act_site(a, b), d * e) for (a, d), (b, e) in zip(T, B)]
    norm = inner(B, B, bits)
    R = (inner(B, Y, bits) / norm).round(130)
    variance = inner(Y, Y, bits) / norm - R * R
    if R.l <= 0 or variance.h < 0:
        raise ArithmeticError("increase precision")
    Z = short_trace(L, n, q, X)
    if Z < R.l**n:
        raise ArithmeticError("inconsistent Rayleigh quotient")
    b = min(X * upper(Z, n, 112), upper(Z - R.l**n, n, 112))
    gap = R.l - b
    if gap <= 0:
        raise ArithmeticError("top eigenvalue not certified, try longer short cycle")
    sd = root(variance, 140).h
    scale = sd / gap
    eig = I(R.l, R.h + sd**2 / gap)
    O = spin(B, q, r, (L - 1) // 2)
    m = (inner(B, O, bits) / norm).round(130)
    return eig, m + I(-2 * scale / r, 2 * scale / r), sd / R.l, b / R.l


def strip(L, q, r, X, D, iters, n, bits, factory=trial):
    T = row(L, q, r, X)
    B = factory(T, D, iters)
    return check(T, B, q, r, X, n, bits)


def log_interval(x):
    return I(ln_bounds(x.l, 104)[0], ln_bounds(x.h, 104)[1])


def certificate(L, q, r, X, D=6, iters=30, n=6, bits=1024, factory=trial):
    a, m, res0, edge0 = strip(L, q, r, X, D, iters, n, bits, factory)
    b, _, res1, edge1 = strip(L + 1, q, r, X, D, iters, n, bits, factory)
    p = log_interval(I(1 / (q * q * X))) / 2 + log_interval(b / a)
    d = (L + 1) // 2
    tail = 2 * (L + 1) * X**L / (L * (1 + X**L))
    mtail = 4 * X**d / (1 + X**d) ** 2
    return (
        p + I(-tail, tail),
        m + I(-mtail, mtail),
        [(res0, edge0), (res1, edge1)],
        p,
        m,
    )
