"""Local formal recursion for the square Ising pressure.

Each state is two matrices and a positive Gram form. Work at X=0, use
the rational metric diag(1, 1-q^2), and retain environment orders < t.
No input from a cylinder, finite rectangle, or a variational optimum.
No file is read by solve(). Optional reference check is separate.
"""

from fractions import Fraction as F
from time import perf_counter
import numpy as np


class Series:
    def __init__(self, q, t, prime=0, leading=False):
        if t < 1 or not 0 < q < 1:
            raise ValueError("expect t >= 1 and 0 < q < 1")
        self.t = t
        self.n = 2 * t + int(leading)
        self.leading = leading
        self.p = prime
        self.dtype = np.int64 if prime else object
        if prime:
            if prime > 10000019 or prime < self.n + 2:
                raise ValueError(
                    "prime outside size bounds (series length + 2 through 10000019)"
                )
            if any(prime % i == 0 for i in range(2, int(prime**0.5) + 1)):
                raise ValueError("expected a prime")
        self.one = self.cast(1)
        self.q = self.cast(q)
        self.d = self.red(self.one - self.q * self.q)
        if not self.q or not self.d:
            raise ValueError("vanishing q or metric")

    def cast(self, x):
        a = F(x)
        if self.p:
            return a.numerator * pow(a.denominator, -1, self.p) % self.p
        return a

    def red(self, a):
        return a % self.p if self.p else a

    def inv(self, a):
        if not a:
            raise ArithmeticError("zero pivot coefficient")
        return pow(int(a), -1, self.p) if self.p else F(1) / a

    def zeros(self, *shape):
        return np.zeros(shape, dtype=self.dtype)

    def product(self, A, B, n=None):
        if n is None:
            n = self.n
        assert A.shape[2] == B.shape[1]
        out = self.zeros(n, A.shape[1], B.shape[2])
        if self.p and A.shape[2] * self.p**2 >= 2**62:
            raise ArithmeticError("smaller prime required")
        for j in range(min(n, len(A))):
            l = min(n - j, len(B))
            out[j : j + l] = self.red(out[j : j + l] + A[j] @ B[:l])
        return out

    def inverse0(self, A):
        n = len(A)
        if self.p and n * self.p**2 >= 2**62:
            raise ArithmeticError("smaller prime required")
        R = np.column_stack([A, np.eye(n, dtype=self.dtype)])
        for j in range(n):
            k = next((i for i in range(j, n) if R[i, j]), None)
            if k is None:
                raise ArithmeticError("singular Gram matrix")
            if k != j:
                R[[k, j]] = R[[j, k]]
            R[j] = self.red(R[j] * self.inv(R[j, j]))
            a = R[:, j].copy()
            a[j] = 0
            R = self.red(R - a[:, None] * R[j])
        return R[:, n:]

    def left_solve(self, G, B):
        H = self.inverse0(G[0])
        Y = self.zeros(*B.shape)
        for j in range(len(Y)):
            R = B[j].copy()
            for k in range(1, j + 1):
                R = self.red(R - G[k] @ Y[j - k])
            Y[j] = self.red(H @ R)
        return Y

    def update(self, A, G):
        a, b = A
        n, m, _ = a.shape
        q, d = self.q, self.d
        # P0=diag(1,0); P1=(q,1)^T (q,d) in rational coordinates.
        neg = self.zeros(n, 2 * m, 2 * m)
        X = self.red(q * a[:-1] + d * b[:-1])
        neg[1:, :m, :m] = self.red(self.red(q * q) * X)
        neg[1:, :m, m:] = self.red(self.red(q * d) * X)
        neg[1:, m:, :m] = self.red(q * X)
        neg[1:, m:, m:] = self.red(d * X)
        pos = self.red(q * neg)
        pos[:, :m, :m] = self.red(pos[:, :m, :m] + a)
        GG = self.zeros(n, 2 * m, 2 * m)
        GG[:, :m, :m] = G
        GG[:, m:, m:] = self.red(d * G)
        return [pos, neg], GG

    def simple(self, A, n, physical=False):
        """Right upper eigenvector with (0,0) component one, and eigenvalue.
        Solve one Taylor coefficient at a time since E(0),B(0) project
        to that first component. No numerical diagonalization.
        """
        q, d = self.q, self.d
        a, b = A
        if physical:
            b = self.red(q * a + d * b)
        m = a.shape[1]
        if self.p and m * self.p**2 >= 2**62:
            raise ArithmeticError("smaller prime required")
        S, T, U, W = (self.zeros(n, m, m) for _ in range(4))
        z = self.zeros(n)
        S[0, 0, 0] = self.one
        z[0] = self.one
        U[0] = a[0] @ S[0]
        W[0] = (
            self.red(b[0] @ S[0])
            if not physical
            else self.red(q * self.red(b[0] @ S[0]))
        )
        Rprev = self.red(W[0] @ b[0].T)
        for j in range(1, n):
            # Unknown S[j],T[j] contribute only via S[j,0,0]=0 at this order.
            for k in range(1, j + 1):
                Y = self.red(q * S[j - k] + d * T[j - k]) if physical else S[j - k]
                U[j] = self.red(U[j] + a[k] @ S[j - k])
                W[j] = self.red(W[j] + b[k] @ Y)
            C, R = self.zeros(m, m), self.zeros(m, m)
            for k in range(j + 1):
                C = self.red(C + U[j - k] @ a[k].T)
                R = self.red(R + W[j - k] @ b[k].T)
            if physical:
                C = self.red(C + q * Rprev)
                T[j] = Rprev
            else:
                C = self.red(C + d * R)
            z[j] = C[0, 0]
            S[j] = C
            for k in range(1, j + 1):
                S[j] = self.red(S[j] - z[k] * S[j - k])
                if physical:
                    T[j] = self.red(T[j] - z[k] * T[j - k])
            assert S[j, 0, 0] == 0
            U[j] = self.red(U[j] + a[0] @ S[j])
            Y = self.red(q * S[j] + d * T[j]) if physical else S[j]
            W[j] = self.red(W[j] + b[0] @ Y)
            Rprev = self.red(R + self.red(b[0] @ Y) @ b[0].T)
        return S, z

    def basis(self, S):
        """Schur elimination by the least nonzero diagonal order."""
        t, m, _ = S.shape
        R = S.copy()
        cols, orders = [], []
        while np.any(R):
            j = next(k for k in range(t) if np.any(R[k]))
            i = next((i for i in range(m) if R[j, i, i]), None)
            if i is None:
                raise ArithmeticError("vanishing leading diagonal, use another prime")
            a = R[j:, i, i].copy()
            c = R[j:, :, i].copy()
            u = self.zeros(self.n, m)
            div = self.inv(a[0])
            for k in range(t - j):
                v = c[k].copy()
                for l in range(1, k + 1):
                    v = self.red(v - a[l] * u[k - l])
                u[k] = self.red(v * div)
            assert u[0, i] == 1
            for k in range(t - j):
                for l in range(k + 1):
                    R[j + k] = self.red(R[j + k] - u[l, :, None] * c[k - l, None, :])
            assert not np.any(R[:, :, i])
            cols.append(u)
            orders.append(j)
        return np.stack(cols, axis=2), tuple(orders)

    def compress(self, A, G):
        if self.leading:
            n = 2 * self.t
            S, _ = self.simple(A, n)
            S = self.product(self.product(S, G, n), S, n)
        else:
            S, _ = self.simple(A, self.t)
        U, orders = self.basis(S)
        if self.leading:
            assert all(j % 2 == 0 for j in orders)
            orders = tuple(j // 2 for j in orders)
        H = self.product(U.transpose(0, 2, 1), G)
        B = self.product(H, U)
        J = self.left_solve(B, H)
        C = [self.product(self.product(J, a), U) for a in A]
        assert C[0][0, 0, 0] == 1 and np.count_nonzero(C[0][0]) == 1
        assert not np.any(C[1][0])
        return C, B, orders

    def logder(self, f):
        assert f[0] == 1
        y = self.zeros(len(f))
        for i in range(1, len(f)):
            z = self.red(i * f[i])
            for j in range(1, i):
                z = self.red(z - f[j] * y[i - j])
            y[i] = z
        return y

    def solve(self, report=None):
        m = self.n
        G = self.zeros(m, 1, 1)
        G[0, 0, 0] = self.one
        A = [G.copy(), self.zeros(m, 1, 1)]
        hist = []
        for j in range(self.t + int(self.leading)):
            A, G = self.update(A, G)
            A, G, orders = self.compress(A, G)
            hist.append(orders)
            if report:
                report(j + 1, orders)
        _, e = self.simple(A, m)
        _, b = self.simple(A, m, physical=True)
        return self.red(self.logder(b) - self.logder(e)).tolist(), hist


def reference(q, n):
    import json
    from pathlib import Path

    data = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )
    return [0] + [
        sum(c * q ** (2 * i) for i, c in enumerate(row))
        for row in data["rows"][1 : n + 1]
    ]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to keep coefficient checks enabled")
    from argparse import ArgumentParser

    p = ArgumentParser()
    p.add_argument("--q", type=F, default=F(3, 5))
    p.add_argument("--t", type=int, default=5)
    p.add_argument("--prime", type=int, default=0)
    p.add_argument("--check", action="store_true")
    p.add_argument(
        "--leading",
        action="store_true",
        help="retain one extra order and examine the first deficit",
    )
    args = p.parse_args()
    engine = Series(args.q, args.t, args.prime, args.leading)
    start = perf_counter()

    def log(j, orders):
        print(j, orders, round(perf_counter() - start, 3), flush=True)

    coeff, hist = engine.solve(log)
    if args.check:
        target = reference(args.q, min(46, 2 * args.t - 1))
        for j, c in enumerate(target):
            assert coeff[j] == engine.cast(c), (j, coeff[j], engine.cast(c))
        print(len(target) - 1, "coefficients matched")
    if args.check and args.leading and len(coeff) <= 47:
        from corner_leading import first_missed

        j = 2 * args.t
        n, c, _ = first_missed(len(hist[-1]), args.q)
        expected = engine.cast(j * c) if n == j else 0
        gap = engine.red(engine.cast(reference(args.q, j)[j]) - coeff[j])
        print("first deficit at", j, "expected", expected, "observed", gap)
        assert expected == gap
    print("n [X^n] g", *[str(c) for c in coeff[1:]], flush=True)
