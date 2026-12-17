"""Rational rotations and tensor-train sweeps.

For small reproducibility checks only. The general a priori parameter
schedule can be very conservative. All decisions in the sweep are exact.
"""

from fractions import Fraction as F
from math import ceil
import numpy as np
from corner_doubling import row
from corner_perron import act_site
from intervals import ln_bounds


def eye(n):
    return np.eye(n, dtype=object) * F(1)


def jacobi(G, D, theta):
    m = len(G)
    if theta <= 0 or D < 1 or G.shape != (m, m):
        raise ValueError("settings")
    if D >= m:
        return eye(m), 0
    H = G.copy() * F(1)
    Q = eye(m)
    steps = 0
    while True:
        W = sum(H[i, j] ** 2 * 2 for i in range(m) for j in range(i))
        if W <= (theta / (2 * m)) ** 2:
            break
        _, i, j = max((abs(H[i, j]), i, j) for i in range(m) for j in range(i))
        x, y, z = H[i, i], H[i, j], H[j, j]

        def rotation(t):
            c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
            return c, s, (c * c - s * s) * y + c * s * (z - x)

        lo, hi = F(0), F(1, 2)
        if rotation(hi)[2] * y > 0:
            hi = -hi
        while True:
            t = (lo + hi) / 2
            c, s, v = rotation(t)
            if abs(v) * 2 <= abs(y):
                break
            if v * y > 0:
                lo = t
            else:
                hi = t
        R = np.array([[c, -s], [s, c]], dtype=object)
        H[:, [i, j]] = H[:, [i, j]] @ R
        H[[i, j], :] = R.T @ H[[i, j], :]
        Q[:, [i, j]] = Q[:, [i, j]] @ R
        if H[i, j] != v:
            raise ArithmeticError("rotation sign")
        steps += 1
    top = sorted(range(m), key=lambda j: H[j, j], reverse=True)[:D]
    return Q[:, top], steps


def plus(L):
    return [np.array([F(1), F(0)], dtype=object).reshape(1, 2, 1, 1) for _ in range(L)]


def transfer(A, q, r, x):
    return [
        act_site(a * F(1, d), b)
        for (a, d), b in zip(row(len(A), q, r, x), A, strict=True)
    ]


def environments(A):
    env = [eye(1)]
    for a in reversed(A):
        env.append(sum(a[:, j, 0, :] @ env[-1] @ a[:, j, 0, :].T for j in (0, 1)))
    return env[::-1]


def compress(A, D, theta):
    env = environments(A)
    norm2 = env[0][0, 0]
    if norm2 <= 0:
        raise ArithmeticError("zero input")
    L = len(A)
    B = A.copy()
    loss = F(0)
    count = 0
    for i in range(L - 1):
        H = B[i].reshape(-1, B[i].shape[-1])
        G = (H @ env[i + 1] @ H.T) * F(1, norm2)
        Q, j = jacobi(G, D, theta)
        count += j
        loss += np.trace(G) - np.trace(Q.T @ G @ Q)
        B[i] = Q.reshape(-1, 2, 1, Q.shape[-1])
        b = B[i + 1]
        B[i + 1] = (Q.T @ H @ b.reshape(b.shape[0], -1)).reshape(
            Q.shape[-1], 2, 1, b.shape[-1]
        )
    if loss >= 1:
        raise ArithmeticError("all mass lost")
    if environments(B)[0][0, 0] != norm2 * (1 - loss):
        raise ArithmeticError("discarded mass")
    return B, loss, count


def dot(A, B):
    E = eye(1)
    for a, b in zip(A, B, strict=True):
        E = sum(a[:, i, 0, :].T @ E @ b[:, i, 0, :] for i in (0, 1))
    return E[0, 0]


def readings(A, q, r, x):
    u = dot(A, A)
    R = dot(A, transfer(A, q, r, x)) / u
    B = A.copy()
    j = (len(A) - 1) // 2
    a = B[j].copy()
    a[:, 0, :, :] -= (2 * q / r) * a[:, 1, :, :]
    a[:, 1, :, :] *= -1
    B[j] = a
    return R, dot(A, B) / u


def params(q, r, x, p):
    if not (q * q + r * r == 1 and min(q, r, x) > 0 and x < 1 and p >= 1):
        raise ValueError("input")
    eps = F(1, 1 << p)
    L = 3
    while (
        8 * L * x ** (L - 1) > eps * (L - 1) * (1 + x ** (L - 1))
        or 16 * x ** ((L + 1) // 2) > eps * (1 + x ** ((L + 1) // 2)) ** 2
    ):
        L += 2
    rad = (1 + x) / 2
    rho = x / rad
    f = 3 ** ceil(8 * rad / (1 - rad) ** 2)
    d = 0
    while True:
        d += 1
        den = 1 - 2 * rho ** (2 * d + 1)
        if den <= 0:
            continue
        t = f * (1 << d) * rho ** (d * d) / den
        if L * t <= (eps * r / 256) ** 2:
            break
    N = 0
    while F(1, 2 * 4**N) > eps * r / 64:
        N += 1
    b = 1
    while 32 * (1 + 2 * L) * x**b > 1:
        b += 1
    return L, 1 << d, t, N, b


def follow(L, q, r, x, D, t, N, b):
    a = (1 - x) / 128
    z = min(x, a / L)
    A = plus(L)
    for_last = 0
    while True:
        for _ in range(b):
            A = transfer(A, q, r, z)
            # If a core is already larger than the full right space,
            # lossless refactorization may be used. Omitted in this reference.
        A, _, _ = compress(A, D, t)
        if z == x:
            if for_last == N:
                return readings(A, q, r, x)
            for_last += 1
        z = min(x, z * (1 + a / L))


def solve(q, r, x, p):
    """Direct, conservative schedule. Avoid large instances in this reference."""
    L, D, t, N, b = params(q, r, x, p)
    R, M = follow(L, q, r, x, D, t, N, b)
    S, _ = follow(L - 1, q, r, x, D, t, N, b)
    l, h = ln_bounds((R / S) ** 2 / (q * q * x), p + 8)
    margin = F(1, 1 << (p + 1))
    return (l / 2 - margin, h / 2 + margin), (M - margin, M + margin)


if __name__ == "__main__":
    q, r, x = F(3, 5), F(4, 5), F(1, 4)
    A = plus(5)
    for i in range(3):
        A = transfer(A, q, r, x)
        A, loss, count = compress(A, 2, F(1, 10**8))
        R, M = readings(A, q, r, x)
        print(
            "rows",
            i + 1,
            "Jacobi rotations",
            count,
            "relative squared loss",
            float(loss),
            "Rayleigh",
            float(R),
            "central spin",
            float(M),
        )
