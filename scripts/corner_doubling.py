"""Certified row-matrix doubling on a square-lattice cylinder.

Only proposals (the SVD sweep) use floating point. The checker contracts
integer cores with outward-rounded integer environments. No spectral
assumptions or presumed SVD accuracy enter a posteriori intervals.
"""

from fractions import Fraction as F
from math import isqrt, lcm
import numpy as np
from intervals import I
from intervals import ln_bounds


def row(L, q, r, X):
    """One MPO, each site a core [left,top,bottom,right] divided by d."""
    if L < 1 or q * q + r * r != 1 or not (0 < q < 1 and 0 < r < 1 and 0 < X < 1):
        raise ValueError(
            "positive rational q,r on the unit circle, positive width and 0<X<1"
        )
    V = np.array([[F(1), q], [F(0), r]], dtype=object)
    base = []
    for i in range(L):
        B = np.zeros((2 if i else 1, 2, 2, 2 if i + 1 < L else 1), dtype=object)
        for a in range(len(B)):
            for t in range(2):
                z = X**t * q ** ((a ^ t) + (t if i + 1 == L else 0))
                B[a, :, :, t if i + 1 < L else 0] += z * np.outer(V[:, t], V[:, t])
        den = lcm(*(x.denominator for x in B.flat))
        base.append((np.frompyfunc(lambda x: int(x * den), 1, 1)(B), den))
    return base


def floats(A):
    return [np.asarray(a, dtype=float) / float(d) for a, d in A]


def square_core(a):
    # a_ij a_jk with both virtual indices paired in lexicographic order
    l, _, _, r = a.shape
    z = sum(
        a[:, None, :, j, None, :, None] * a[None, :, None, j, :, None, :]
        for j in (0, 1)
    )
    return z.reshape(l * l, 2, 2, r * r)


def square(A):
    return [(square_core(a), d * d) for a, d in A]


def propose(A, D, prec=52):
    """Right isometries by QR, then truncated left-to-right SVD."""
    B = floats(A)
    for i in range(len(B) - 1, 0, -1):
        l, _, _, r = B[i].shape
        Q, R = np.linalg.qr(B[i].reshape(l, 4 * r).T, mode="reduced")
        B[i] = Q.T.reshape(-1, 2, 2, r)
        B[i - 1] = B[i - 1] @ R.T
    for i in range(len(B) - 1):
        l, _, _, r = B[i].shape
        U, s, Vt = np.linalg.svd(B[i].reshape(l * 4, r), full_matrices=False)
        k = min(D, len(s))
        B[i] = U[:, :k].reshape(l, 2, 2, k)
        b = B[i + 1]
        B[i + 1] = ((s[:k, None] * Vt[:k]) @ b.reshape(r, -1)).reshape(
            k, 2, 2, b.shape[3]
        )
    z = 1 << prec
    fix = np.frompyfunc(lambda x: int(round(x * z)), 1, 1)
    return [(fix(a), z) for a in B]


def inner(A, B, bits):
    """Certified Frobenius inner product. Errors use column sums of |core|."""
    if len(A) != len(B):
        raise ValueError("width")
    z = 1 << bits
    M = np.array([[z]], dtype=object)
    err = 0
    for (a, d), (b, e) in zip(A, B):
        denom = d * e
        P = 0
        scale = 0
        if a.shape[1:3] != b.shape[1:3]:
            raise ValueError("physical dimensions")
        for i in range(2):
            for j in range(a.shape[2]):
                U = a[:, i, j, :]
                V = b[:, i, j, :]
                P = P + U.T @ (M @ V)
                scale += max(abs(U).sum(axis=0)) * max(abs(V).sum(axis=0))
        M = (P + denom // 2) // denom
        err = (err * scale + denom - 1) // denom + 1
    if M.shape != (1, 1):
        raise ValueError("final boundary")
    return I(F(int(M[0, 0] - err), z), F(int(M[0, 0] + err), z))


def spin(A, q, r, pos):
    out = A.copy()
    a, d = A[pos]
    b = a.copy()
    w = -2 * q / r
    b[:, 0, :, :] = a[:, 0, :, :] * w.denominator + a[:, 1, :, :] * w.numerator
    b[:, 1, :, :] = -a[:, 1, :, :] * w.denominator
    out[pos] = b, d * w.denominator
    return out


def root(x, bits):
    """Outward sqrt at nonnegative arguments."""
    z = 1 << bits
    if x.h < 0:
        raise ValueError("negative square")

    def floor(f):
        return isqrt(max(0, (f * z * z) // 1))

    return I(F(floor(x.l), z), F(floor(x.h) + 1, z))


def audit(A, D, steps, bits=320, prec=52, factory=propose):
    """Produce and certify A^(2^steps). Error norm is absolute."""
    if steps < 0 or D < 1 or bits < 30 or not 2 <= prec <= 60:
        raise ValueError("settings")
    sq = inner(A, A, bits)
    error = F(0)
    history = []
    shift = 0
    for j in range(steps):
        # Divide the square by a power of 2 in exact arithmetic. The
        # certificate uses these units until the next step, even if k<0.
        Y = square(A)
        yy = inner(Y, Y, bits)
        mag = root(yy, bits).h
        k = mag.numerator.bit_length() - mag.denominator.bit_length()
        if mag < F(2) ** k:
            k -= 1
        fac = F(2) ** k
        a, d = Y[-1]
        Y[-1] = (a * fac.denominator, d * fac.numerator)
        shift = 2 * shift + k
        # The next line is untrusted. Only its explicit rational output is used.
        C = factory(Y, D, prec)
        norm2 = inner(C, C, bits)
        delta = yy / (fac * fac) + norm2 - inner(Y, C, bits) * 2
        residual = root(delta, bits).h
        error = residual + error * (2 * root(sq, bits).h + error) / fac
        error = F(-((-error * (1 << bits)) // 1), 1 << bits)
        estimated = root(norm2, bits)
        if estimated.l <= 0:
            raise ArithmeticError("increase bits")
        history.append((1 << (j + 1), residual / estimated.l, error / estimated.l))
        A, sq = C, norm2
    return A, sq, error, history, shift


def cylinder(L, q, r, X, D, steps, bits=320, prec=52, factory=propose):
    A, sq, error, history, shift = audit(row(L, q, r, X), D, steps, bits, prec, factory)
    norm = root(sq, bits)
    if error >= norm.l:
        raise ArithmeticError("inconclusive certificate, raise rank or precision")
    Z = I((norm.l - error) ** 2, (norm.h + error) ** 2)
    pos = (L - 1) // 2
    obs = inner(A, spin(A, q, r, pos), bits) / sq
    margin = 2 * error / (r * norm.l)
    return Z * (F(2) ** (2 * shift)), obs + I(-margin, margin), history


def certificate(L, q, r, X, D=4, steps=4, bits=320, prec=52, factory=propose):
    Z, M, hist = cylinder(L, q, r, X, D, steps, bits, prec, factory)
    W, _, hist2 = cylinder(L + 1, q, r, X, D, steps, bits, prec, factory)
    length = 2 << steps
    n = min(L, length)
    tail = (2 * L + 2) * X**n / (n * (1 - X))
    small = F(1, q * q * X)
    ln = lambda z: I(*ln_bounds(z, 92))
    ratio = W / Z
    pressure = ln(small) / 2 + I(ln(ratio.l).l, ln(ratio.h).h) / length
    d = min((L + 1) // 2, length)
    mag_tail = 4 * X**d / (1 - X)
    return pressure + I(-tail, tail), M + I(-mag_tail, mag_tail), hist, hist2
