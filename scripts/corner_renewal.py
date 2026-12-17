"""Boundary run moments and positive renewal weights.
Compute mod X^(2*k) by the same compressed columns as corner_words.py.
The call to solve_boundary uses no pressure table or reference values.
"""

from fractions import Fraction as F
import numpy as np
from corner_words import Words


class Boundary(Words):
    def __init__(self, q, k, prime=0):
        if k < 2:
            raise ValueError("expected k >= 2")
        super().__init__(q, k, prime)
        self.n = 2 * k

    def principal(self, A):
        n, d, _ = A.shape
        e = self.zeros(n, d, 1)
        lam = self.zeros(n, 1, 1)
        e[0, 0, 0] = lam[0, 0, 0] = self.one
        for j in range(1, n):
            for i in range(1, j + 1):
                e[j] = self.red(e[j] + A[i] @ e[j - i])
                if i < j:
                    e[j] = self.red(e[j] - lam[i, 0, 0] * e[j - i])
            lam[j, 0, 0] = e[j, 0, 0]
            e[j, 0, 0] = 0
        return lam, e

    def solve_boundary(self, num):
        n = self.n
        G = self.zeros(n, 1, 1)
        G[0, 0, 0] = self.one
        A = [G.copy(), self.zeros(n, 1, 1)]
        hist = []
        for j in range(n):
            A, G = self.update(A, G)
            A, G, ords = self.compress(A, G)
            hist.append(ords)
        if self.p and A[0].shape[1] * self.p**2 >= 2**62:
            raise ArithmeticError("prime too large")
        lam, e = self.principal(A[0])
        prod = self.product
        eG = prod(e.transpose(0, 2, 1), G)
        h = self.left_solve(prod(eG, e), eG)
        unit = self.zeros(n, 1, 1)
        unit[0, 0, 0] = self.one
        ilam = self.left_solve(lam, unit)
        P = self.red(A[0] - self.q * A[1])
        B = self.zeros(*P.shape)
        for i in range(n):
            B[i:] = self.red(B[i:] + ilam[i, 0, 0] * P[: n - i])
        # Direct u_j and Schur complement f_j are evaluated separately.
        z = w = e
        moments = [unit[:, 0, 0].tolist()]
        renewal = [self.zeros(n).tolist()]
        for j in range(1, num + 1):
            z = prod(B, z)
            moments.append(prod(h, z)[:, 0, 0].tolist())
            w = prod(B, w)
            f = prod(h, w)
            renewal.append(f[:, 0, 0].tolist())
            w = self.red(w - prod(e, f))
        return moments, renewal, hist


def order(row):
    return next((j for j, x in enumerate(row) if x), len(row))


def multiply(a, b, p=0):
    out = [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(len(a))]
    return [x % p for x in out] if p else out


def verify(U, FN, p=0):
    n = len(U[0])
    for t in range(1, len(U)):
        z = [0] * n
        for i in range(1, t + 1):
            c = multiply(FN[i], U[t - i], p)
            z = [x + y for x, y in zip(z, c)]
        if p:
            z = [x % p for x in z]
        if z != U[t]:
            raise ArithmeticError("renewal identity failed")


if __name__ == "__main__":
    from argparse import ArgumentParser
    from time import perf_counter

    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--k", type=int, default=4)
    ap.add_argument("--q", type=F, default=F(1, 2))
    ap.add_argument("--prime", type=int, default=0)
    ap.add_argument("--num", type=int, default=0)
    args = ap.parse_args()
    wall = perf_counter()
    b = Boundary(args.q, args.k, args.prime)
    U, FN, hist = b.solve_boundary(args.num or 2 * args.k)
    verify(U, FN, args.prime)
    print(
        "rank", len(hist[-1]), "mod X^", b.n, "seconds", round(perf_counter() - wall, 3)
    )
    for j, row in enumerate(FN[1:], 1):
        m = order(row)
        print(j, m, row[m : m + min(2, b.n - m)])
