"""Taylor coefficients about independent horizontal chains, and the first winding term.

Use a cylinder with m > n to get the infinite plane through order n.
Plain floats are diagnostic only.  The same recurrence works over fractions
on rational test cases and with arbitrary-precision mpmath numbers.
"""

import math
import numpy as np


def parameters(K, H, lib=math):
    """The zero-field radial parameter is excluded."""
    if not K > 0 or not H > 0:
        raise ValueError("Use K,H positive. Spin reversal handles negative H.")
    q = lib.exp(-2 * K)
    r = lib.sqrt(-lib.expm1(-4 * K))
    s = lib.sinh(H)
    c = q / (lib.cosh(H) + lib.sqrt(r * r + s * s))
    rho = lib.exp(-2 * lib.asinh(s / r))
    return q, c, rho


def modes(q, c, sqrt=math.sqrt):
    gap = sqrt((1 - c * c) ** 2 + 4 * (c * q) ** 2)
    a = 2 * c * q / (gap + 1 - c * c)
    lam = (1 + c * c + gap) / 2
    gamma = c * c * (1 - q * q) / lam**2
    return lam, gamma, a


def kron_change(v, a, m, inverse=False):
    """Apply [[1,-a],[a,1]] on every tensor factor or invert it."""
    out = v.copy()
    b = -a if inverse else a
    for i in range(m):
        x = out.reshape(-1, 2, 1 << i)
        u, w = x[:, 0, :], x[:, 1, :]
        u[:], w[:] = u - b * w, b * u + w
    if inverse:
        out /= (1 + a * a) ** m
    return out


def coefficients(q, c, n, m=None, sqrt=math.sqrt):
    """Return lambda_+, [u^j]p (j>=1; zero placeholder at 0), [u^j]M.

    m<=n is useful to isolate winding around a finite circumference.
    """
    m = max(3, n + 1) if m is None else m
    if m < 3 or n < 0:
        raise ValueError("Require m >= 3 and n >= 0")
    lam, gamma, a = modes(q, c, sqrt)
    one = 1 + 0 * a
    typ = float if isinstance(a, (float, np.floating)) else object
    size = 1 << m
    counts = np.array([i.bit_count() for i in range(size)], dtype=int)
    diag = np.array([gamma**i for i in range(m + 1)], dtype=typ)[counts]
    spin = np.array([(m - 2 * i) * one / m for i in range(m + 1)], dtype=typ)[counts]
    # D_j(s) = [u^j] product over the m vertical bonds.
    ds = np.zeros((min(n, m) + 1, size), dtype=typ)
    ds[0] = one
    powers = np.array([c * c, one, one, one / (c * c)], dtype=typ)
    ix = np.arange(size)
    for i in range(m):
        fac = powers[2 * ((ix >> i) & 1) + ((ix >> ((i + 1) % m)) & 1)]
        for j in range(min(i + 1, n), 0, -1):
            ds[j] += fac * ds[j - 1]
    v0 = np.zeros(size, dtype=typ)
    v0[0] = one
    eig, vs, xs, ys = [one], [v0], [], []
    press, mag, den = [0 * one], [], []
    for k in range(n + 1):
        if k:
            tmp = sum(ds[j] * ys[k - j] for j in range(1, min(k, m) + 1))
            v = kron_change(tmp, a, m, True)
            for j in range(1, k):
                v -= eig[j] * vs[k - j]
            eig.append(v[0])
            v[0] = 0 * one
            v[1:] /= 1 - diag[1:]
            vs.append(v)
            conv = sum((i * press[i] * eig[k - i] for i in range(1, k)), 0 * one)
            press.append((eig[k] - conv * m / k) / m)
        xs.append(kron_change(vs[k], a, m))
        ys.append(kron_change(diag * vs[k], a, m))
        mixed = sum(xs[j] * ys[k - j] for j in range(k + 1))
        den.append(mixed.sum())
        mag.append(
            ((spin * mixed).sum() - sum(den[j] * mag[k - j] for j in range(1, k + 1)))
            / den[0]
        )
    return lam, press, mag


def winding(q, c, m, sqrt=math.sqrt):
    """[u^m](p_m - p) via the Poisson kernel and a Legendre polynomial."""
    _, gamma, a = modes(q, c, sqrt)
    var = ((1 / c - c) * a / (1 + a * a)) ** 2
    x = (1 + gamma**2) / (1 - gamma**2)
    p0, p1 = 1 + 0 * x, x
    for j in range(2, m):
        p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
    return var**m * p1 / m


def evaluate(K, H, n, lib=math):
    """Series approximation and analytic truncation errors (exclude rounding)."""
    q, c, rho = parameters(K, abs(H), lib)
    lam, P, M = coefficients(q, c, n, sqrt=lib.sqrt)
    p = 2 * K + abs(H) - lib.log1p(c * c * rho) + lib.log(lam)
    p += sum(v * rho**j for j, v in enumerate(P))
    mag = sum(v * rho**j for j, v in enumerate(M))
    t = rho ** (n + 1) / (1 - rho)
    return p, mag if H > 0 else -mag, t / (n + 1), 2 * M[0] * t


if __name__ == "__main__":
    for K, H in [(math.log(2) / 2,) * 2, (0.04, 0.4), (0.3, 1.2), (0.45, 0.1)]:
        print("K H rho", K, H, parameters(K, H)[2])
        for n in (3, 6, 9, 12):
            print("n p M truncation bounds", n, *evaluate(K, H, n))
