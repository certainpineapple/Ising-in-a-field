"""Exact field response via marked tensor sweeps in the horizontal coupling."""

from fractions import Fraction as F
from math import comb
from axis_sweep import Horizontal
from rod_field import Response, transform, disc_radius, map_point, compose
from intervals import ln_bounds, decimal


class Marked(Horizontal):
    """Each terminal bond holds the zeroth through second log-X derivatives."""

    def __init__(self, X, Z, b):
        super().__init__(X, Z, b)

    def vacuum(self, m):
        a = super().vacuum(m)
        a[-1] = self.zeros(self.t, 1, 2, 3)
        a[-1][0, 0, 0, 0] = self.one
        return a

    def count_column(self, A):
        out = []
        for j, h in enumerate(A):
            t, l, _, r = h.shape
            old = 3 if j else 1
            if j + 1 < len(A):
                z = self.zeros(t, old, l, 2, 3, r)
                for a in range(old):
                    z[:, a, :, 0, a, :] = h[:, :, 0, :]
                    for b in range(a, 3):
                        z[:, a, :, 1, b, :] = comb(b, a) * h[:, :, 1, :]
                out.append(z.reshape(t, old * l, 2, 3 * r))
            else:
                if r != 3:
                    raise ArithmeticError("missing counter")
                z = self.zeros(t, old, l, 2, 3)
                for a in range(old):
                    for b in range(a, 3):
                        for d in range(b, 3):
                            x = comb(d, b) * comb(b, a)
                            z[:, a, :, 1, d] += x * h[:, :, 1, d - b]
                            if a == b:
                                z[:, a, :, 0, d] += x * h[:, :, 0, d - b]
                out.append(z.reshape(t, old * l, 2, 3))
        return out

    def finish3(self, A):
        M = self.zeros(self.t, 1, 1)
        M[0, 0, 0] = self.one
        for a in A:
            M = self.mul(M, self.flip(a, self.t)[:, :, 0, :], self.t)
        if any(u != 0 for row in M[1::2, 0] for u in row):
            raise ArithmeticError("unexpected odd powers")
        return [Response(*row) for row in M[::2, 0]]

    def log3(self, a):
        out = [Response(0)]
        for i in range(1, self.b + 1):
            out.append(a[i] - sum(k * out[k] * a[i - k] for k in range(1, i)) / F(i))
        return out

    def weights3(self):
        # Boundary cancellation also depends on the field.
        X = Response(self.X, self.X, self.X)
        u = [Response(1)]
        rows = [u]
        for b in range(1, self.b + 1):
            for k in range(1, b + 1):
                for l in range(1, k + 1):
                    h = X**k * self.Z**l
                    v = 1 / (1 - h)
                    u = [v * (a - h * b0) for a, b0 in zip([0] + u, u + [0])]
            rows.append(u)
        return rows

    def pressure(self):
        W = self.weights3()
        f = [Response(0)] * (self.b + 1)
        for m, sgn in ((self.b, 1), (self.b - 1, -1)):
            if not m:
                continue
            A = self.vacuum(m)
            prev = [Response(0)] * (self.b + 1)
            for i in range(len(W[-1])):
                A = self.compress(self.count_column(self.column(A)))
                g = self.log3(self.finish3(A))
                for k in range(1, self.b + 1):
                    if i < len(W[k]):
                        f[k] += sgn * W[k][i] * (g[k] - prev[k])
                prev = g
        return f


def directional(n, X, Z):
    obj = Marked(X, Z, n)
    f = obj.pressure()
    # Convert Y^i to eta^k, Y=eta/(1+eta).
    c = [f[0]] + [
        sum((-1) ** (k - i) * comb(k - 1, i - 1) * f[i] for i in range(1, k + 1))
        for k in range(1, n + 1)
    ]
    return c, max(map(len, obj.ranks), default=1)


def evaluate(X, Y, Z, n, bits=90):
    X, Y, Z = F(X), F(Y), F(Z)
    if not all(0 < x < 1 for x in (X, Y, Z)) or n < 1:
        raise ValueError("require X,Y,Z in the open unit interval, n>=1")
    d, R = disc_radius(X)
    z = map_point(Y, d)
    c, rank = directional(n, X, Z)
    g = compose(c, transform(n, F(1, d)))
    val = sum(v * z**i for i, v in enumerate(g))
    tail = z ** (n + 1) / (1 - z)
    u = X / R
    ep, em, ec = u * tail, 2 * u * tail, 4 * u / (1 - u) * tail
    lo, hi = ln_bounds(X * X * Y * Z, bits)
    return rank, dict(
        p=(-hi / 4 + max(0, val.a - ep), -lo / 4 + min(X, val.a + ep)),
        M=(max((1 - X) / (1 + X), 1 - 2 * val.b - em), min(1, 1 - 2 * val.b + em)),
        chi=(max(0, 4 * val.c - ec), min((1 + X) / (1 - X), 4 * val.c + ec)),
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser()
    p.add_argument("--n", type=int, default=3)
    p.add_argument("--X", type=F, default=F(1, 16))
    p.add_argument("--Y", type=F, default=F(1, 64))
    p.add_argument("--Z", type=F, default=None)
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    X, Y, Z = a.X, a.Y, a.Z if a.Z is not None else a.Y
    rank, res = evaluate(X, Y, Z, a.n)
    print("order", a.n, "rank", rank, "length", comb(a.n + 2, 3) + 1)
    for key, (lo, hi) in res.items():
        print(key, decimal(lo, 14, False), decimal(hi, 14, True))
    if a.check:
        import rod_field

        if res != rod_field.evaluate(X, Y, Z, a.n)[2]:
            raise ArithmeticError("eigenvalue comparison")
        print("matched exact intervals")
