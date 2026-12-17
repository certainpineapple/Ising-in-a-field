"""Bidirectional power-series sweep for open Ising rectangles.

The two approximate rows have t coefficients, but the corrected scalar has
2*t coefficients. Zero entries of the weight array denote prescribed plus
spins. Negative sites have weight x*Y^2*weight, adjacent negative pairs
gain 1/Y. The shape and weights need not be translation invariant.
"""

import numpy as np
from fractions import Fraction as F


class Sweep:
    def __init__(self, Y, t, p=0):
        # Elementwise paths reduce between products. The matrix inner
        # dimension is checked separately by mul before each operation.
        if t < 1 or (p and not 2 < p <= 10000019):
            raise ValueError()
        self.p = p
        self.t = t
        self.n = 2 * t
        self.dtype = np.int64 if p else object
        self.one = self.cast(1)
        self.Y = self.cast(Y)
        self.W = self.inv(self.Y)
        self.ranks = []
        self.stats = {}

    def cast(self, x):
        if not self.p:
            return F(x)
        v = F(x)
        return v.numerator * pow(v.denominator, -1, self.p) % self.p

    def inv(self, x):
        return pow(int(x), -1, self.p) if self.p else F(1) / x

    def red(self, x):
        return x % self.p if self.p else x

    def zeros(self, *shape):
        return np.zeros(shape, dtype=self.dtype)

    def mul(self, A, B, t):
        l, d = A.shape[1:]
        m = B.shape[2]
        if d != B.shape[1]:
            raise ArithmeticError("dimension")
        if self.p and d * self.p**2 >= 2**62:
            raise ArithmeticError("smaller prime needed")
        C = self.zeros(t, l, m)
        for k in range(min(t, len(A))):
            a = min(t - k, len(B))
            C[k : k + a] = self.red(C[k : k + a] + A[k] @ B[:a])
        return C

    def factor(self, Z):
        # Primitive columns U and multipliers V, Z=UV mod X^t.
        t, d, n = Z.shape
        U, V, orders = [], [], []
        R = Z.copy()
        while True:
            nz = np.flatnonzero(R)
            if len(nz) == 0:
                break
            j, i, b = map(int, np.unravel_index(nz[0], R.shape))
            row = R[:, i, :].copy()
            a = row[j:, b]
            v = R[j:, :, b].copy()
            u = self.zeros(t, d)
            inv = self.inv(a[0])
            for h in range(t - j):
                u[h] = self.red(v[h] * inv)
                if h + 1 < t - j:
                    v[h + 1 :] = self.red(
                        v[h + 1 :] - a[1 : t - j - h, None] * u[h, None, :]
                    )
            for h in range(t - j):
                R[j + h :] = self.red(
                    R[j + h :] - u[h, None, :, None] * row[j : t - h, None, :]
                )
            assert not np.any(R[:, i])
            U.append(u)
            V.append(row)
            orders.append(j)
        if not U:
            raise ArithmeticError("zero train")
        return np.stack(U, axis=2), np.stack(V, axis=1), orders

    def compress(self, B):
        B = B.copy()
        t = self.t
        for i in range(len(B) - 1, 0, -1):
            _, l, _, r = B[i].shape
            U, V, _ = self.factor(B[i].reshape(t, l, 2 * r).transpose(0, 2, 1))
            B[i] = U.transpose(0, 2, 1).reshape(t, -1, 2, r)
            a = B[i - 1].shape[1]
            B[i - 1] = self.mul(
                B[i - 1].reshape(t, 2 * a, l), V.transpose(0, 2, 1), t
            ).reshape(t, a, 2, -1)
        for i in range(len(B) - 1):
            _, l, _, r = B[i].shape
            U, V, orders = self.factor(B[i].reshape(t, 2 * l, r))
            self.ranks.append(tuple(orders))
            B[i] = U.reshape(t, l, 2, -1)
            b = B[i + 1].shape[-1]
            B[i + 1] = self.mul(V, B[i + 1].reshape(t, r, 2 * b), t).reshape(
                t, -1, 2, b
            )
        return B

    def vacuum(self, L):
        a = self.zeros(self.t, 1, 2, 1)
        a[0, 0, 0, 0] = self.one
        return [a] * L

    def update(self, A, w, full=False):
        # Add one row. full=True retains the full lift for scalar correction.
        n = self.n if full else self.t
        B = []
        for i, (h, c) in enumerate(zip(A, w, strict=True)):
            l, r = h.shape[1], h.shape[-1]
            L = 1 if i == 0 else 2
            R = 1 if i + 1 == len(w) else 2
            z = self.zeros(n, L, l, 2, R, r)
            m = self.t
            z[:m, :, :, 0, 0, :] = self.red(h[:, :, 0, :] + h[:, :, 1, :])[
                :, None, :, :
            ]
            if c:
                d = min(m, n - 1)
                c = self.red(self.cast(c) * self.red(self.Y * self.Y))
                v = self.red(self.red(h[:d, :, 0, :] + self.W * h[:d, :, 1, :]) * c)
                z[1 : d + 1, 0, :, 1, R - 1, :] = v
                if L == 2:
                    z[1 : d + 1, 1, :, 1, R - 1, :] = self.red(v * self.W)
            B.append(z.reshape(n, L * l, 2, R * r))
        return B

    def pair(self, A, B):
        # Contract through the inter-row weights G=[[1,1],[1,W]].
        M = self.zeros(self.n, 1, 1)
        M[0, 0, 0] = self.one
        for a, b in zip(A, B, strict=True):
            z = self.red(b[:, :, 0, :] + b[:, :, 1, :])
            y = self.red(b[:, :, 0, :] + self.W * b[:, :, 1, :])
            c = self.mul(a[:, :, 0, :].transpose(0, 2, 1), M, self.n)
            d = self.mul(a[:, :, 1, :].transpose(0, 2, 1), M, self.n)
            M = self.red(self.mul(c, z, self.n) + self.mul(d, y, self.n))
        return M[:, 0, 0]

    def states(self, rows):
        v = self.vacuum(len(rows[0]))
        out = [v]
        for row in rows:
            v = self.compress(self.update(v, row))
            out.append(v)
        return out

    def solve(self, rows):
        m = len(rows)
        L = len(rows[0])
        left = self.states(rows[:-1]) if m > 1 else [self.vacuum(L)]
        r = self.vacuum(L)
        z = self.zeros(self.n)
        for i in range(m - 1, -1, -1):
            B = self.update(r, rows[i], True)
            z = self.red(z + self.pair(left[i], B))
            if i:
                r = self.compress([v[: self.t] for v in B])
                z = self.red(z - self.pair(left[i], r))
        if z[0] != 1:
            raise ArithmeticError("bad vacuum")
        return z.tolist()

    def central(self, rows):
        # For comparison only: no correction.
        j = len(rows) // 2
        a = self.states(rows[:j])[-1]
        b = self.states(rows[j:][::-1])[-1]
        return self.pair(a, b).tolist()

    def ratio(self, orig, changed):
        return quotient(self.solve(orig), self.solve(changed), self.p)


def enumerate_box(rows, Y, n):
    m, l = len(rows), len(rows[0])
    out = [F(0)] * n
    for s in range(1 << (m * l)):
        k = s.bit_count()
        if k >= n:
            continue
        c = F(1)
        edges = 0
        for j in range(m * l):
            if s >> j & 1:
                i, h = divmod(j, l)
                c *= rows[i][h]
                edges += (s >> (j + l)) & 1
                if h + 1 < l:
                    edges += (s >> (j + 1)) & 1
        out[k] += c * Y ** (2 * k - edges)
    return out


def step_box(t):
    # Finite lexicographic step. Release (0,0) between the two domains.
    n = 2 * t - 1
    w = 2 * n - 1
    a = [[1] * w for _ in range(n)]
    a[0][: n - 1] = [0] * (n - 1)
    b = [row.copy() for row in a]
    b[0][n - 1] = 0
    return a, b


def quotient(a, b, p=0):
    if not len(b) or b[0] != 1:
        raise ValueError("unit constant required")
    z = []
    for i, x in enumerate(a):
        y = x - sum(b[j] * z[i - j] for j in range(1, i + 1))
        z.append(y % p if p else y)
    return z
