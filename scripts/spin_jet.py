"""Resonance amplitudes from local column gates with r=rho*(1+z).
Only sites 1..k are needed for the minimal Lie length. No Gaussian formulas
are used in resvec. All arrays contain modular int64 coefficients.
"""

import argparse
from math import comb, gcd
import numpy as np
from spin_cost import cost


def resvec(k, maxp=0, p=65521, g=17, rho=None, maxell=0):
    if rho is None:
        if (p - 1) % k:
            raise ValueError()
        rho = pow(g, (p - 1) // k, p)
    assert pow(rho, k, p) == 1 and all(pow(rho, j, p) != 1 for j in range(1, k))
    levels = {
        cost(k, l): l
        for l in range(k % 2 or 2, k - 1, 2)
        if (not maxp or cost(k, l) <= maxp) and (not maxell or l <= maxell)
    }
    if not levels:
        raise ValueError("empty resonance range")
    n = max(levels)
    if (n + 2) * (k + 1) * p * p > 2**60:
        raise ArithmeticError("arithmetic capacity")
    size = 1 << k
    wt = [i.bit_count() for i in range(size)]
    # r=rho*(1+z)
    # inv0[k] = z/(1-r^k)
    H = np.array(
        [[pow(rho, i, p) * comb(i, x) % p for i in range(k + 1)] for x in range(n + 2)],
        np.int64,
    )
    D = (-H.copy()) % p
    D[0] = (D[0] + 1) % p
    D[0, 0] = 1
    D[:-1, k] = D[1:, k].copy()
    inv = np.zeros((n + 1, k + 1), np.int64)
    inv[0] = [pow(int(a), -1, p) for a in D[0]]
    for i in range(1, n + 1):
        inv[i] = -np.sum(D[1 : i + 1] * inv[i - 1 :: -1], axis=0) % p * inv[0] % p
    H = H[:, wt, None]
    inv = inv[:, wt, None]

    def gate(v, i):
        m = 1 << i
        A = v.reshape(v.shape[0], -1, 4, m, v.shape[-1])
        a, b, d, e = A[:, :, 0], A[:, :, 1], A[:, :, 2], A[:, :, 3]

        def cshift(z):
            y = np.zeros_like(z)
            y[..., 1:] = z[..., :-1]
            return y

        l = d + cshift(e)
        return np.stack([e, l, b + cshift(e), a + cshift(b + l)], axis=2).reshape(
            v.shape
        )

    def scale(x, v):
        z = np.zeros_like(v)
        for i in range(min(len(v), len(x))):
            z[i:] += x[i] * v[: len(v) - i]
        return z % p

    def times(A, v):
        n, _, c = v.shape
        z = np.zeros_like(v)
        for i, j in zip(*np.nonzero(A[:n, :c])):
            z[i:, :, j:] += A[i, j] * v[: n - i, :, : c - j]
        return z % p

    v = np.zeros((n + 1, size, max(levels.values()) + 1), np.int64)
    v[0, 0, 0] = 1
    states = [v]
    prev = [v] * (k - 1)
    lam = [None]
    ans = {}
    for b in range(1, n + 1):
        c = max(l for a, l in levels.items() if a >= b) + 1

        # Discard c-orders after their first resonance. Higher c-orders
        # cannot be needed for any subsequent requested numerator.
        def take(v):
            return v[: n - b + 1, :, :c]

        u = np.zeros_like(take(v))
        fresh = []
        for i in range(k - 1):
            fresh.append(u)
            u = (u + gate(take(prev[i]), i)) % p
        lam.append(u[:, 0].copy())
        z = scale(H, u)
        z[:, 0] = 0
        for j in range(1, b):
            z -= times(lam[j], take(states[b - j]))
        z %= p
        if b in levels:
            ans[c - 1] = int(z[0, -1, c - 1])
            assert not any(z[0, -1, : c - 1])
        else:
            assert not any(z[0, -1])
        if b == n:
            break
        v = scale(inv, z)
        v[:-1, -1] = v[1:, -1].copy()
        states.append(v)
        prev = [(v + t) % p for t in fresh]
    return ans


def odd(q, r, p):
    h = q // 2
    u = (1 - r) * pow(1 + r, -1, p) % p
    a = r * pow(1 - r * r, -1, p) % p
    return pow(2, h - 1, p) * u * pow(a, h * (h + 1), p) % p


def even(q, r, p):
    h = q // 4
    v = (r - 1) * pow(r + 1, -1, p) % p
    if q % 4 == 0:
        return (
            pow(2, 2 * h - 2, p)
            * pow(r * pow(1 - r * r, -1, p), 2 * h * h, p)
            * pow(v, 2 * h + 2, p)
            % p
        )
    a = r * pow(1 - r * r, -1, p) % p
    u = (r * r - 1) * pow(r * r + 1, -1, p) % p
    return -v * v * pow(4, -1, p) * pow(a, 2 * h * (h + 1), p) * pow(u, 2 * h, p) % p


def verify(q, p=65521, g=17, j=1, small=False):
    if (p - 1) % q or gcd(q, j) != 1:
        raise ValueError("no such root")
    r = pow(g, j * (p - 1) // q, p)
    out = resvec(q, p=p, rho=r, maxell=(2 if small else 0))
    if q - 2 in out:
        assert out[q - 2] == pow(1 - r, q, p) * pow(q, -2, p) % p
    if q % 2:
        assert out[1] ** 2 % p == odd(q, r, p) ** 2 % p
    if q % 2 == 0:
        assert out[2] == even(q, r, p), (q, p, j, out[2], even(q, r, p))
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--q", type=int)
    cli.add_argument("--p", type=int, default=65521)
    cli.add_argument("--g", type=int, default=17)
    cli.add_argument("--j", type=int, default=1)
    cli.add_argument("--small", action="store_true")
    opt = cli.parse_args()
    if opt.q:
        print(opt.q, verify(opt.q, opt.p, opt.g, opt.j, opt.small))
    else:
        for q in range(3, 10):
            print(q, verify(q))
