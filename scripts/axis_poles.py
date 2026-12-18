"""Finite-field tests and exact pole formulas for the anisotropic pressure."""

from math import comb, gcd, prod
from fractions import Fraction as Q
import numpy as np

P = 1000003


def times(u, v, p):
    a = [0] * (len(u) + len(v) - 1)
    for j, c in enumerate(u):
        if c:
            for k, d in enumerate(v):
                a[j + k] += c * d
    return [z % p for z in a]


def trim(u):
    while u and not u[-1]:
        u.pop()
    return u


def divide(u, v, p):
    a = trim(u[:])
    out = [0] * max(0, len(a) - len(v) + 1)
    inv = pow(v[-1], -1, p)
    while len(a) >= len(v):
        j = len(a) - len(v)
        w = a[-1] * inv % p
        out[j] = w
        for i, c in enumerate(v):
            a[i + j] = (a[i + j] - w * c) % p
        trim(a)
    return out, a


def gcdpoly(a, b, p):
    while b:
        a, b = b, divide(a, b, p)[1]
    return [x * pow(a[-1], -1, p) % p for x in a]


def value(u, z, p):
    a = 0
    for x in reversed(u):
        a = (a * z + x) % p
    return a


def factors(n, X, p=P):
    """First possible homogeneous pole, indexed by minimal (points,runs)."""
    out = {}
    for k in range(1, n + 1):
        for l in range(1, min(k, (n - k + 2) // 2) + 1):
            v = [1] + [0] * (l - 1) + [(-pow(X, k, p)) % p]
            for d in range(2, gcd(k, l) + 1):
                if k % d == l % d == 0:
                    v, r = divide(v, out[k // d, l // d], p)
                    if r:
                        raise ArithmeticError("cyclotomic")
            out[k, l] = v
    return out


def denominator(n, X, p=P):
    den = [1]
    for (k, l), v in factors(n, X, p).items():
        e = 2 * n - 1 if k == l == 1 else n - k - 2 * l + 3
        for _ in range(e):
            den = times(den, v, p)
    return den


def interpolate(xs, ys, p=P):
    a, base = [0] * len(xs), [1]
    for z, y in zip(xs, ys, strict=True):
        c = (int(y) - value(a, z, p)) * pow(value(base, z, p), -1, p) % p
        for i, v in enumerate(base):
            a[i] = (a[i] + c * v) % p
        base = times(base, [-z, 1], p)
    return trim(a)


def inverse_batch(a, p):
    ans = np.ones_like(a)
    e = p - 2
    while e:
        if e % 2:
            ans = ans * a % p
        e //= 2
        a = a * a % p
    return ans


def strips(n, X, z, p=P):
    """Batched strip coefficients in F_p. Assemble the ordered series in Y."""
    if not 1 <= n <= 14 or not 2 * n < p <= 2000003:
        raise ValueError("use 1..14 and prime 2n<p<=2000003")
    z = np.array(z, dtype=np.int64) % p
    X = np.asarray(X, dtype=np.int64) % p
    field = [np.ones_like(z)]
    for _ in range(n):
        field.append(field[-1] * X % p)

    def loglam(b):
        N = 1 << b
        masks = sorted(range(N), key=int.bit_count)
        weights = [a.bit_count() for a in range(N)]

        def subs(a):
            t = a
            while t:
                t = (t - 1) & a
                yield t

        sub = [list(subs(a)) for a in range(N)]
        sup = [[] for _ in masks]
        h = np.empty((N, len(z)), dtype=np.int64)
        Z = [np.ones_like(z)]
        for i in range((b + 1) // 2):
            Z.append(Z[-1] * z % p)
        for a in range(N):
            for t in sub[a]:
                sup[t].append((a, weights[a] - weights[t]))
            h[a] = Z[(a & ~(a << 1)).bit_count()] * field[weights[a]] % p
        h[0] = 0
        if np.any(h == 1):
            raise ValueError("sample at a strip singularity")
        div = inverse_batch((1 - h) % p, p)
        lam = [np.ones_like(z)]
        lg = [np.zeros_like(z)]
        f = [np.zeros((n + 1 - k, len(z)), dtype=np.int64) for k in weights]
        g = [np.zeros_like(a) for a in f]
        f[0][0] = 1
        for j in range(n):
            for a in masks[1:]:
                k = weights[a]
                if k + j > n:
                    break
                shift = sum(
                    (g[t][j - d] for t, d in sup[a] if d <= j), np.zeros_like(z)
                )
                shift -= sum(lam[j - i] * f[a][i] for i in range(j))
                shift %= p
                # g = h*(1+eta)^(-k)*psi, psi is the subset sum of f.
                rest = sum(f[t][j] for t in sub[a])
                # g*(1+eta)^k = h*psi
                v = (
                    h[a] * rest
                    + shift
                    - sum(comb(k, l) * g[a][j - l] for l in range(1, min(k, j) + 1))
                ) % p
                f[a][j] = v * div[a] % p
                g[a][j] = (f[a][j] - shift) % p
            lam.append(
                sum(
                    (g[a][j + 1 - k] for a, k in sup[0] if k <= j + 1), np.zeros_like(z)
                )
                % p
            )
            acc = sum(i * lg[i] * lam[j + 1 - i] for i in range(1, j + 1))
            lg.append((lam[-1] - (acc % p) * pow(j + 1, -1, p)) % p)
        return lg

    a, b = loglam(n), loglam(n - 1)
    c = [(u - v) % p for u, v in zip(a, b)]
    return [[0] * len(z)] + [
        (sum(comb(j - 1, i - 1) * c[i] for i in range(1, j + 1)) % p).tolist()
        for j in range(1, n + 1)
    ]


def reconstruct(n, X=5, p=P, extra=12, verify=True):
    dens = [None] + [denominator(b, X, p) for b in range(1, n + 1)]
    xs = []
    for z in range(2, p):
        if all(
            pow(X, k, p) * pow(z, l, p) % p != 1
            for k in range(1, n + 1)
            for l in range(1, min(k, n - k + 1) + 1)
        ):
            xs.append(z)
            if len(xs) == len(dens[n]) + extra:
                break
    if len(xs) < len(dens[n]) + extra:
        raise ValueError("not enough samples")
    fs = strips(n, X, xs, p)
    sol = [None]
    for b in range(1, n + 1):
        den = dens[b]
        ys = [(value(den, z, p) * a) % p for z, a in zip(xs, fs[b])]
        num = interpolate(xs[: len(den)], ys[: len(den)], p)
        if verify:
            if any(value(num, z, p) != a for z, a in zip(xs, ys)):
                raise ArithmeticError(("interpolation", b))
            if num[0] != 0 or (b * num[-1] + den[-1]) % p:
                raise ArithmeticError(("infinity", b))
        sol.append((num, den))
    return sol


def drift(k, w):
    def L(t):
        return t / (1 - t)

    return -2 + (k - 2) * L(w ** (k + 1)) - (k + 2) * L(w ** (k - 1))


def leading(b, k, w):
    V = (1 - w**k) ** (2 * k - 2) / prod((1 - w**i) ** 4 for i in range(1, k))
    return V * drift(k, w) ** (b - k)


def principal(frac, k, b, X, p=P):
    num, den = frac
    for _ in range(b - k + 1):
        den, r = divide(den, [1, (-pow(X, k, p)) % p], p)
        if r:
            raise ArithmeticError("factor not present")
    z = pow(X, -k, p)
    return value(num, z, p) * pow(value(den, z, p), -1, p) % p


def check(n, X=5, p=P, report=False):
    sol = reconstruct(n, X, p)
    invs = strips(n, pow(X, -1, p), [pow(i, -1, p) for i in range(2, 5)], p)
    data = []
    for b in range(1, n + 1):
        num, den = sol[b]
        g = gcdpoly(num, den, p)
        bad = []
        for k in range(3, b + 1):
            a = leading(b, k, Q(1, X))
            v = a.numerator * pow(a.denominator, -1, p) % p
            if v != principal(sol[b], k, b, X, p):
                bad.append(k)
        for i, u in enumerate(invs[b], 2):
            if (
                u + value(num, i, p) * pow(value(den, i, p), -1, p) + pow(b, -1, p)
            ) % p:
                raise ArithmeticError(("inversion", b))
        if report:
            print(
                b,
                "degree",
                len(den) - 1,
                "removed",
                len(g) - 1,
                "failures",
                bad,
                flush=True,
            )
        data.append((len(den) - 1, len(g) - 1, bad))
    return data


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=9)
    ap.add_argument("--X", type=int, default=5)
    args = ap.parse_args()
    check(args.n, args.X, report=True)
