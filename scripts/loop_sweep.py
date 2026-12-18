"""Finite-length cancellation and compressed row histories for loop coefficients."""

from fractions import Fraction as F
from axis_sweep import Horizontal
from corner_sweep import Sweep


def degree(n):
    return sum(max(0, n - 2 * ((k + 1) // 2) + 1) for k in range(1, n + 1))


class LoopSweep(Horizontal):
    def __init__(self, r, c, n, p=0, correct=True):
        if n < 2 or (p and p <= n):
            raise ValueError("order or characteristic")
        Sweep.__init__(self, 1, n // 2 + 1 if correct else n + 1, p)
        self.b, self.correct = n, correct
        self.r, self.c = self.cast(r), self.cast(c)
        if not self.r:
            raise ValueError("need nonzero horizontal parameter")
        self.ri = self.inv(self.r)

    def column(self, A, full=False):
        n = self.n if full else self.t
        B = []
        for i, h in enumerate(A):
            l, r = h.shape[1], h.shape[-1]
            L, R = 1 + int(i > 0), 1 + int(i + 1 < len(A))
            z = self.zeros(n, L, l, 2, R, r)
            # Apply C^(up+down) to the horizontal bit, then diag(1,r).
            for up in range(L):
                for down in range(R):
                    a, b = h[:, :, 0, :], h[:, :, 1, :]
                    for _ in range(up + down):
                        a, b = b, self.red(a + self.c * b)
                    k = min(n - down, len(a))
                    z[down : down + k, up, :, 0, down, :] = a[:k]
                    z[down : down + k, up, :, 1, down, :] = self.red(self.r * b[:k])
            B.append(z.reshape(n, L * l, 2, R * r))
        return B

    def seam(self, A, B, n):
        M = self.zeros(n, 1, 1)
        M[0, 0, 0] = self.one
        for a, b in zip(A, B, strict=True):
            z = self.zeros(n, a.shape[-1], b.shape[-1])
            for j in range(2):
                t = self.mul(a[:, :, j, :].transpose(0, 2, 1), M, n)
                v = self.mul(t, b[:, :, j, :], n)
                z = self.red(z + (self.ri if j else 1) * v)
            M = z
        return M[:, 0, 0]

    def finish(self, A):
        M = self.zeros(self.t, 1, 1)
        M[0, 0, 0] = self.one
        for a in A:
            M = self.mul(M, a[:, :, 0, :], self.t)
        return M[:, 0, 0]

    def coeffs(self, v):
        if v[0] != 1 or v[1] != 0:
            raise ArithmeticError("vacuum or one edge")
        return v[: self.b + 1].tolist()

    def weights(self):
        v = [self.one]
        rows = [v]
        x = self.one
        powers = []
        for j in range(1, self.b + 1):
            x = self.red(x * self.r)
            powers.append(x)
            for h in powers[: 2 * (j // 2)]:
                if h == 1:
                    raise ValueError("singular filter")
                inv = self.inv(self.red(1 - h))
                v = [
                    self.red(inv * self.red(a - h * b))
                    for a, b in zip([0] + v, v + [0])
                ]
            if len(v) != degree(j) + 1:
                raise ArithmeticError("filter degree")
            rows.append(v)
        return rows

    def pressure(self):
        W = self.weights()
        f = [0] * (self.b + 1)
        for m, sgn in [(self.b, 1), (self.b - 1, -1)]:
            prev = [0] * (self.b + 1)
            for i, row in enumerate(self.rectangles(m, len(W[-1]))):
                if not i:
                    continue
                log = self.log(row)
                for k in range(2, self.b + 1):
                    if i <= len(W[k]):
                        f[k] = self.red(f[k] + sgn * W[k][i - 1] * (log[k] - prev[k]))
                prev = log
        return f


def verify(n=5, r=5, c=7, p=1000003, correct=True):
    from loop_core import directional

    M = LoopSweep(r, c, n, p, correct)
    ans = M.pressure()
    if p:
        expected = [a[0] for a in directional(n, [r], c, p)]
    else:
        from loop_core import read

        table = read()
        if n > max(table):
            raise ValueError(
                "rational comparison uses the stored table through order nine"
            )
        expected = [0, 0]
        for b in range(2, n + 1):
            N, D = table[b]
            expected.append(
                sum(v * F(r) ** i * F(c) ** (2 * j) for i, j, v in N)
                / (b * sum(v * F(r) ** i for i, v in enumerate(D)))
            )
    if ans != expected:
        raise ArithmeticError((ans, expected))
    return ans, 1 + degree(n), max(map(len, M.ranks), default=1)


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser()
    cli.add_argument("--n", type=int, default=5)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--prime", type=int, default=1000003)
    args = cli.parse_args()
    print(
        "coefficients, max length, max rank",
        verify(args.n, p=args.prime, correct=not args.full),
    )
