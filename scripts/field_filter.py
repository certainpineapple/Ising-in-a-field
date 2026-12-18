"""Binomial filtering of the square Ising magnetization.
The finite-order values describe the approximant. 'sufficient' computes a
separate, conservative order bound and never treats this as an achieved order.
"""

from fractions import Fraction as F
from math import comb, ceil, factorial
from pressure_inverse import evalpoly, series_table
from inverse_bounds import sqrt_down


def free_chi(q, L):
    """Free square of radius L. Sum C(0,x) and the transmission across all exit edges.
    Four integer channels, transfer divided by a common normalization.
    """
    q = F(q)
    if not 0 < q < 1 or L < 1:
        raise ValueError("free square parameters")
    w = 2 * L + 1
    N = 1 << w
    a, b = q.numerator, q.denominator
    weight = []
    for s in range(N):
        k = ((s ^ (s >> 1)) & (N // 2 - 1)).bit_count()
        weight.append(a**k * b ** (w - 1 - k))
    Z = [1] * N
    V = Z[:]
    T = [0] * N
    B = [0] * N
    for i in range(w):
        if i:
            for j in range(w):
                k = 1 << j
                for low in range(0, N, 2 * k):
                    for s in range(low, low + k):
                        for channel in [Z, V, T, B]:
                            x, y = channel[s], channel[s + k]
                            channel[s] = b * x + a * y
                            channel[s + k] = a * x + b * y
        for s in range(N):
            z = weight[s]
            M = w - 2 * s.bit_count()
            edge = (
                (M if i == 0 or i == w - 1 else 0) + 2 - 2 * ((s & 1) + (s >> (w - 1)))
            )
            Z[s] *= z
            if i == L and (s >> L) & 1:
                z = -z
            T[s] = z * (T[s] + V[s] * M)
            B[s] = z * (B[s] + V[s] * edge)
            V[s] *= z
    if sum(V) != 0:
        raise ArithmeticError("spin flip")
    return F(sum(T), sum(Z)), (1 - q) / (1 + q) * F(sum(B), sum(Z))

def constants(q, radius=3):
    q = F(q)
    if not 0 < q < 1:
        raise ValueError("q must lie between zero and one")
    tau = 1 - (2 * q / (1 - q * q)) ** 4
    if tau > 0:
        a, C = tau / 4, 4
    else:

        _, beta = free_chi(q, radius)
        if not 0 < beta < 1:
            raise ValueError("increase the free-box radius for this q")
        a, C = (1 - beta) / (radius + 1), ceil(1 / beta)
    r0 = ceil(4 / a)
    # exp(-a*r0/2) <= 2**(-floor(a*r0/2)).
    while (64 * C * r0 - 1).bit_length() > a * r0 // 2:
        r0 *= 2
    c = F(1, 64 * r0)
    return a, C, r0, c, ceil(24 / (a * c)), ceil(2 + 64 * C / a**2)


def errors(A, D, m, k):
    # For eta=1/(2Am) and N=16Am^2.
    return F(
        D * (2 * A * (m + k) ** 2) ** k + factorial(k) * (8 * A * m) ** (k + 1), 1 << m
    )


def sufficient(q, bits, radius=3):
    if bits < 0:
        raise ValueError("invalid accuracy")
    q = F(q)
    *_, A, D = constants(q, radius)
    m = max(1, bits)
    while True:
        n = 16 * A * m * m
        J1 = errors(A, D, m, 1) + (n + 1) * errors(A, D, m, 0)
        rho = J1 * (1 + q**4) ** 2 / (2 * q**4)
        if rho <= F(1, 1 << bits):
            return n, m, F(1, 2 * A * m), rho
        m += 1


def weights(n, m, eta):
    eta = F(eta)
    if not 1 <= m <= n or not 0 < eta < 1:
        raise ValueError("invalid order or eta")
    w = [F(1)] * m
    for j in range(m, n + 1):
        w.append(w[-1] - comb(j - 1, m - 1) * eta**m * (1 - eta) ** (j - m))
    return w


def zero_m(q, bits):
    q = F(q)
    if not 0 < q < 1 or bits < 8:
        raise ValueError("temperature or precision")
    s = max(F(0), 1 - (2 * q / (1 - q * q)) ** 4)
    y = s
    for _ in range(3):
        y = sqrt_down(y, bits + 16)
    # Several square-root roundings near zero may amplify. Verify by eighth powers.
    if y**8 == s:
        return y, y
    d = F(1, 1 << bits)
    if y**8 < s <= (y + d) ** 8:
        return y, y + d
    lo, hi = 0, 1 << bits
    tgt = (s.numerator << (8 * bits)) // s.denominator
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**8 <= tgt:
            lo = mid
        else:
            hi = mid
    return F(lo, 1 << bits), F(hi, 1 << bits)


def filtered(q, n, m, eta, table=None):
    q = F(q)
    a = series_table() if table is None else table
    if not 0 < q < 1 or not 1 <= n < len(a):
        raise ValueError("q or order")
    w = weights(n, m, eta)
    return [F(1)] + [-2 * w[j] * evalpoly(a[j], q * q) for j in range(1, n + 1)]


def evaluate(poly, X, M0):
    # Values are affine in M0. Use both interval endpoints for enclosures.
    X, M0 = F(X), F(M0)
    if not 0 <= X <= 1 or not 0 <= M0 <= 1:
        raise ValueError("X or M0")
    p = poly + [M0 - sum(poly)]
    jx = [t * X**j for j, t in enumerate(p)]
    return {
        "M": sum(jx),
        "chi": -2 * sum(j * t for j, t in enumerate(jx)),
        "p-2K-h": -sum(t / (2 * j) for j, t in enumerate(jx) if j),
    }


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(2, 5))
    p.add_argument("--x", type=F, default=F(99, 100))
    p.add_argument("--n", type=int, default=46)
    p.add_argument("--m", type=int, default=6)
    p.add_argument("--eta", type=F, default=F(1, 4))
    p.add_argument("--bits", type=int, default=32)
    p.add_argument("--radius", type=int, default=3)
    arg = p.parse_args()
    a = None
    P = filtered(arg.q, arg.n, arg.m, arg.eta, a)
    Mlo, Mhi = zero_m(arg.q, 130)
    print("Trial approximant only, n =", arg.n)
    for key, v in evaluate(P, arg.x, (Mlo + Mhi) / 2).items():
        print(key, float(v))
    n, m, eta, rho = sufficient(arg.q, arg.bits, arg.radius)
    print(
        "Separate sufficient order (not computed) for relative tolerance 2^-"
        + str(arg.bits)
    )
    print("N =", n, "m =", m, "eta =", eta, "rho <= 2^-" + str(arg.bits))
