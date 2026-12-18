"""Pressure via exact reachable column modules, without an environment eigensolve.
Run --q 1/2 --k 12 --crt to reconstruct 47 coefficients over Q.
The truncated ring used for the module is F_p[X]/X^k. A failed
Gram pivot is reported; no rational-lift assumption on the other
pivots is used.
"""

from fractions import Fraction as F
import numpy as np
from math import isqrt
from time import perf_counter
from corner_series import Series, reference


class Words(Series):
    def __init__(self, q, k, prime=0):
        super().__init__(q, 2 * k, prime)
        self.k = k
        self.lengths = []

    def column_basis(self, Z):
        k, m, n = Z.shape
        U = []
        orders = []
        R = Z.copy()
        while R.shape[2]:
            hits = np.flatnonzero(R)
            if not len(hits):
                break
            j, i, b = np.unravel_index(hits[0], R.shape)
            j = int(j)
            a = R[j:, i, b].copy()
            v = R[j:, :, b].copy()
            if b != R.shape[2] - 1:
                R[:, :, b] = R[:, :, -1]
            R = R[:, :, :-1]
            u = self.zeros(k, m)
            inv = self.inv(a[0])
            for l in range(k - j):
                u[l] = self.red(v[l] * inv)
                if l + 1 < k - j:
                    v[l + 1 :] = self.red(
                        v[l + 1 :] - a[1 : k - j - l, None] * u[l, None, :]
                    )
            assert u[0, i] == 1
            row = R[j:, i, :].copy()
            for l in range(k - j):
                if np.any(u[l]):
                    R[j + l :] = self.red(
                        R[j + l :] - u[l, None, :, None] * row[: k - j - l, None, :]
                    )
            assert not np.any(R[:, i])
            U.append(u)
            orders.append(j)
        assert U, "expected a nonzero vacuum"
        return np.stack(U, axis=2), tuple(orders)

    def reach(self, A):
        k, m = self.k, A[0].shape[1]
        B = self.zeros(k, m, m)
        B[0] = np.eye(m, dtype=self.dtype)
        length = k * m
        for step in range(1, 2 * k + 1):
            W = np.concatenate([self.product(C, B, k) for C in A], axis=2)
            U, ords = self.column_basis(W)
            new = sum(k - j for j in ords)
            assert 0 < new <= length
            if new == length:
                break
            length = new
            B = self.zeros(k, m, len(ords))
            for i, j in enumerate(ords):
                B[j:, :, i] = U[: k - j, :, i]
        self.lengths.append(step)
        return U, ords

    def compress(self, A, G):
        low, ords = self.reach(A)
        U = self.zeros(self.n, *low.shape[1:])
        U[: self.k] = low
        H = self.product(U.transpose(0, 2, 1), G)
        B = self.product(H, U)
        J = self.left_solve(B, H)
        C = [self.product(self.product(J, a), U) for a in A]
        assert C[0][0, 0, 0] == 1 and np.count_nonzero(C[0][0]) == 1
        assert not np.any(C[1][0])
        return C, B, ords


def primes(n):
    for p in range(9999999, n, -2):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def crt(q, k, report=True):
    q = F(q)
    if not 0 < q < 1 or k < 1:
        raise ValueError("need 0 < q < 1 and k positive")
    n = 4 * k - 1
    den = (q * q).denominator
    caps = [den ** (2 * j) for j in range(n + 1)]
    u = [0] * (n + 1)
    M = 1
    log = []
    for p in primes(n + 4):
        if not (
            q.denominator % p
            and q.numerator % p
            and (q.denominator**2 - q.numerator**2) % p
        ):
            continue
        start = perf_counter()
        try:
            w = Words(q, k, p)
            z, hist = w.solve()
        except ArithmeticError as err:
            if report:
                print("rejected field", p, err, flush=True)
            continue
        log.append(
            dict(prime=p, residues=z, dimensions=list(map(len, hist)), reach=w.lengths)
        )
        if M > 2 * caps[-1]:
            if any((a - b * c) % p for a, b, c in zip(u, z, caps, strict=True)):
                raise ArithmeticError("extra prime failed")
            if report:
                print("extra prime matched", p, flush=True)
            break
        inv = pow(M, -1, p)
        u = [
            a + M * (((b * c - a) * inv) % p)
            for a, b, c in zip(u, z, caps, strict=True)
        ]
        M *= p
        u = [a - M if 2 * a > M else a for a in u]
        if report:
            print(
                "prime",
                p,
                "bits",
                M.bit_length(),
                "need",
                (2 * caps[-1]).bit_length(),
                "max rank",
                max(map(len, hist)),
                "sec",
                round(perf_counter() - start, 2),
                flush=True,
            )
    else:
        raise ArithmeticError("not enough usable fields")
    if any(abs(a) > c for a, c in zip(u, caps, strict=True)):
        raise ArithmeticError("integer exceeds root bound")
    return [F(a, b) for a, b in zip(u, caps, strict=True)], log


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to keep coefficient checks enabled")
    from argparse import ArgumentParser
    from pathlib import Path
    import json

    p = ArgumentParser()
    p.add_argument("--q", type=F, default=F(1, 2))
    p.add_argument("--k", type=int, default=4)
    p.add_argument("--prime", type=int, default=0)
    p.add_argument("--crt", action="store_true")
    p.add_argument("--check", action="store_true")
    p.add_argument("--save", type=Path)
    args = p.parse_args()
    if args.save and not args.crt:
        p.error("--save requires --crt")
    if args.crt:
        z, log = crt(args.q, args.k)
        cast = F
        if args.save:
            obj = dict(
                q=str(args.q),
                k=args.k,
                quantity="j [X^j](p-2K-h)",
                coeff=[str(c) for c in z],
                fields=log,
            )
            args.save.write_text(
                json.dumps(obj, indent=1) + "\n", encoding="utf8", newline="\n"
            )
    else:
        w = Words(args.q, args.k, args.prime)
        start = perf_counter()
        z, hist = w.solve(
            lambda j, h: print(
                j, w.lengths[-1], h, round(perf_counter() - start, 3), flush=True
            )
        )
        cast = w.cast
    if args.check:
        target = reference(args.q, len(z) - 1)
        if z[: len(target)] != [cast(v) for v in target]:
            raise ArithmeticError("reference mismatch")
        print(len(target) - 1, "matched")
    print("last", len(z) - 1, z[-1])
