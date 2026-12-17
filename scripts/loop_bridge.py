"""Substitute the directional pressure table in the loop coordinates."""

from axis_table import table
from loop_core import read
from axis_poles import value
import numpy as np


def bridge(r=7, b=8, n=9, p=1000003):
    """Compare [u^i t^j], i<=b,j<=n, after s=t*u/(1-u)^2."""
    cold = table()
    loop = read()
    if not (
        1 <= b <= max(cold)
        and 2 <= n <= max(loop)
        and 0 < r < p
        and b + n < p <= 1000003
    ):
        raise ValueError("unsupported table order or modulus")
    span = 2 * n + 1
    length = (b + 1) * span
    I = np.zeros(length, np.int64)
    I[0] = 1
    u = np.roll(I, span)
    t = np.roll(I, 1)

    def times(x, y):
        v = (np.convolve(x % p, y % p)[:length] % p).reshape(-1, span)
        v[:, n + 1 :] = 0
        return v.ravel()

    def powers(x, k):
        ans = [I]
        for _ in range(k):
            ans.append(times(ans[-1], x))
        return np.array(ans)

    def inv(x):
        y = pow(int(x[0]), -1, p)
        return powers((I - y * (x % p)) % p, b + n).sum(axis=0) % p * y % p

    def log(x):
        if x[0] % p != 1:
            raise ArithmeticError("logarithm at non-unit constant")
        a = powers(I - x, b + n)
        return -sum(a[i] * pow(i, -1, p) for i in range(1, len(a))) % p

    def sq(x):
        return times(x, x)

    xu = inv(sq(I - u))
    xi = times(u, xu)
    s = times(t, xi)
    fac = I + times(t, xu)
    D = times(I + r * u, I + times(u, s))
    X = times(times(u + r * I, fac), inv(D))
    Y = times((1 - r) ** 2 * u, inv(times(I + u * r, u + I * r)))
    Z = times(sq(I - s), inv(times(I + times(u, s), fac)))
    pref = log(times(I + u, inv(D)))
    dx = max(i for i, j, v in cold[b][1])
    dz = max(j for i, j, v in cold[b][1])
    Xs, Ys, Zs = powers(X, dx), powers(Y, b), powers(Z, dz)

    def poly(vals):
        C = np.zeros((dx + 1, dz + 1), dtype=np.int64)
        for i, j, v in vals:
            C[i, j] = v % p
        A = C @ Zs % p
        return sum(times(x, a) for x, a in zip(Xs, A) if a.any()) % p

    ans = -pref
    for k in range(1, b + 1):
        N, D = cold[k]
        h = times(poly(N), inv(poly(D)))
        ans = (ans + pow(k, -1, p) * times(Ys[k], h)) % p
    observed = np.zeros_like(ans)
    T = powers(t, n)
    W = powers(xi, b)
    for k in range(2, n + 1):
        N, D = loop[k]
        den = pow(k * value(D, r, p), -1, p)
        f = [0] * (k - 1)
        for i, j, w in N:
            f[j] = (f[j] + w * pow(r, i, p) * den) % p
        for d in range(2, min(b, k) + 1):
            observed = (observed + f[k - d] * times(T[k], W[d])) % p
    if np.any((ans - observed) % p):
        raise ArithmeticError(np.argwhere(((ans - observed) % p).reshape(-1, span)))
    return (b + 1) * (n + 1)


if __name__ == "__main__":
    print("matched modular coefficients", sum(bridge(r) for r in (2, 3, 7, 43, 127)))
