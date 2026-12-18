"""Directional pressure by finite-length cancellation and truncated tensor sweeps."""

from fractions import Fraction as F
from math import comb
import numpy as np
from corner_sweep import Sweep


class Horizontal(Sweep):
    """t^2 = Y. Across columns a flip costs t, within a column each run costs Z."""

    def __init__(self, X, Z, b, p=0, correct=False):
        if b < 1 or p and p <= 2 * b:
            raise ValueError(
                "use a positive order and characteristic zero or a prime exceeding twice the order"
            )
        super().__init__(1, b + 1 if correct else 2 * b + 1, p)
        self.b, self.correct = b, correct
        self.X, self.Z = self.cast(X), self.cast(Z)

    def flip(self, h, n):
        d = min(len(h), n)
        z = self.zeros(n, *h.shape[1:])
        z[:d] = h[:d]
        k = min(d, n - 1)
        z[1 : k + 1] = self.red(z[1 : k + 1] + h[:k, :, ::-1, :])
        return z

    def column(self, A, full=False):
        n = self.n if full else self.t
        B = []
        for i, h in enumerate(A):
            l, r = h.shape[1], h.shape[-1]
            L, R = 1 + int(i > 0), 1 + int(i + 1 < len(A))
            z = self.zeros(n, L, l, 2, R, r)
            u = self.flip(h, n)
            z[:, :, :, 0, 0, :] = u[:, :, 0, :][:, None, :, :]
            v = self.red(u[:, :, 1, :] * self.X)
            z[:, 0, :, 1, R - 1, :] = self.red(v * self.Z)
            if L == 2:
                z[:, 1, :, 1, R - 1, :] = v
            B.append(z.reshape(n, L * l, 2, R * r))
        return B

    def seam(self, A, B, n):
        M = self.zeros(n, 1, 1)
        M[0, 0, 0] = self.one
        for a, b in zip(A, B, strict=True):
            z = self.flip(b, n)
            tmp = self.mul(a[:, :, 0, :].transpose(0, 2, 1), M, n)
            tmp2 = self.mul(a[:, :, 1, :].transpose(0, 2, 1), M, n)
            M = self.red(
                self.mul(tmp, z[:, :, 0, :], n) + self.mul(tmp2, z[:, :, 1, :], n)
            )
        return M[:, 0, 0]

    def finish(self, A):
        M = self.zeros(self.t, 1, 1)
        M[0, 0, 0] = self.one
        for a in A:
            M = self.mul(M, self.flip(a, self.t)[:, :, 0, :], self.t)
        return M[:, 0, 0]

    def rectangles(self, m, L):
        a = self.vacuum(m)
        yield [self.one] + [0] * self.b
        if self.correct:
            prefixes = [a]
            z = [self.zeros(self.n) for _ in range(L + 1)]
            for i in range(L):
                full = self.column(prefixes[-1], True)
                a = self.compress([t[: self.t] for t in full])
                prefixes.append(a)
                for j in range(min(i, L - i - 1) + 1):
                    k = i + j + 1
                    z[k] = self.red(
                        z[k] + (1 + (i != j)) * self.seam(full, prefixes[j], self.n)
                    )
                for j in range(1, min(i + 1, L - i - 1) + 1):
                    k = i + j + 1
                    z[k] = self.red(
                        z[k] - (1 + (i + 1 != j)) * self.seam(a, prefixes[j], self.n)
                    )
                yield self.coeffs(z[i + 1])
        else:
            for _ in range(L):
                a = self.compress(self.column(a))
                yield self.coeffs(self.finish(a))

    def coeffs(self, v):
        if v[0] != 1 or np.any(v[1::2]):
            raise ArithmeticError("bad vacuum or odd powers")
        return v[0 : 2 * self.b + 1 : 2].tolist()

    def log(self, v):
        z = [0]
        for i in range(1, self.b + 1):
            r = i * v[i] - sum(z[j] * v[i - j] for j in range(1, i))
            z.append(r % self.p if self.p else r)
        return [0] + [
            z[i] * pow(i, -1, self.p) % self.p if self.p else F(z[i], i)
            for i in range(1, self.b + 1)
        ]

    def weights(self):
        u = [self.one]
        rows = [u]
        for b in range(1, self.b + 1):
            for k in range(1, b + 1):
                for l in range(1, k + 1):
                    if self.p:
                        h = pow(self.X, k, self.p) * pow(self.Z, l, self.p) % self.p
                    else:
                        h = self.X**k * self.Z**l
                    if h == 1:
                        raise ValueError("singular finite-length filter")
                    v = self.inv(self.red(1 - h))
                    u = [
                        self.red(v * self.red(a - h * b0))
                        for a, b0 in zip([0] + u, u + [0])
                    ]
            rows.append(u)
        return rows

    def pressure(self):
        p = self.p
        W = self.weights()
        L = len(W[-1])
        if L != 1 + comb(self.b + 2, 3):
            raise ArithmeticError("degree")
        f = [0] * (self.b + 1)
        for m, sgn in [(self.b, 1), (self.b - 1, -1)]:
            if m == 0:
                continue
            prev = [0] * (self.b + 1)
            for i, row in enumerate(self.rectangles(m, L)):
                if i == 0:
                    continue
                log = self.log(row)
                for k in range(1, self.b + 1):
                    if i <= len(W[k]):
                        f[k] = self.red(f[k] + sgn * W[k][i - 1] * (log[k] - prev[k]))
                prev = log
        return f


def verify(n, X, Z, p, correct):
    from axis_poles import strips
    from rod_field import rod_log

    S = Horizontal(X, Z, n, p, correct)
    v = S.pressure()
    if p:
        ref = [r[0] for r in strips(n, X, [Z], p)]
    else:
        h = rod_log(n, F(X), F(Z))
        ref = [0] + [
            sum(comb(j - 1, i - 1) * h[i] for i in range(1, j + 1))
            for j in range(1, n + 1)
        ]
    if v != ref:
        raise ArithmeticError((v, ref))
    return v, max(map(len, S.ranks), default=1)


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=5)
    ap.add_argument("--prime", type=int, default=1000003)
    ap.add_argument("--X", type=int, default=5)
    ap.add_argument("--Z", type=int, default=7)
    ap.add_argument("--correct", action="store_true")
    a = ap.parse_args()
    val, rank = verify(a.n, a.X, a.Z, a.prime, a.correct)
    print("coefficients", val, "width", 1 + comb(a.n + 2, 3), "rank", rank)
