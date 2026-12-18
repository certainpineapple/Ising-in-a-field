"""Independent checks of shifted cuts and the variational error.
Exact polynomial checks use rational row construction. The spectral
checks use double precision and are separate from the general proof.
"""

from fractions import Fraction as F
from itertools import product
import unittest
import numpy as np


def row(W, q, r, x, periodic=False):
    V = np.array([[1, q], [0, r]], dtype=object if isinstance(q, F) else float)
    w = np.ones((1, 1), dtype=V.dtype)
    for _ in range(W):
        w = np.kron(w, V)
    d = []
    for s in product([0, 1], repeat=W):
        m = sum(a != b for a, b in zip(s[1:], s[:-1]))
        m += int(s[0] != s[-1]) if periodic else s[0] + s[-1]
        d.append(q**m * x ** sum(s))
    return (w * np.array(d)) @ w.T


def half(W, n, q, r, d):
    # Exact coefficients of the unnormalized state before the
    # partial trace. Embed each power as a separate column.
    V = np.array([[1, q], [0, r]], dtype=object)
    W0 = np.ones((1, 1), dtype=object)
    for _ in range(W):
        W0 = np.kron(W0, V)
    rows = []
    for i in range(1 << W):
        cut = (i ^ (i << 1)).bit_count()
        rows.append((i.bit_count(), q**cut))
    U = np.full((1 << W, d + 1), F(0), dtype=object)
    U[0, 0] = F(1)
    for _ in range(n):
        a = W0.T @ U
        U = np.full_like(a, F(0))
        for i, (k, z) in enumerate(rows):
            if k <= d:
                U[i, k:] = z * a[i, : d + 1 - k]
        U = W0 @ U
    return U


def exact_R(a, b, n, d):
    P = half(a + b, n, F(3, 5), F(4, 5), d).reshape(1 << a, 1 << b, d + 1)
    R = []
    norm = []
    for k in range(d + 1):
        M = sum(P[:, :, j] @ P[:, :, k - j].T for j in range(k + 1))
        norm.append(np.trace(M))
        R.append((M - sum(norm[j] * R[k - j] for j in range(1, k + 1))) / norm[0])
    return R


def swap(A, B):
    return [sum(np.sum(A[j] * B[k - j]) for j in range(k + 1)) for k in range(len(A))]


def columns(q, r, x, m):
    C = np.array([[[1.0]], [[0.0]]])
    for _ in range(m):
        a, b = C
        zero = np.kron(np.array([[1.0, 0.0], [0.0, 0.0]]), a)
        neg = x * np.kron(np.array([[q * q, q * r], [q * r, r * r]]), q * a + r * b)
        C = np.stack([zero + q * neg, r * neg])
    return C


def trace_vec(A, L):
    # First site most significant. Construct the vector explicitly.
    out = []
    for word in product([0, 1], repeat=L):
        M = np.eye(len(A[0]))
        for j, i in enumerate(word):
            M = M @ (A[i].conj().T if j % 2 else A[i])
        out.append(np.trace(M))
    return np.array(out)


def pair(C, A):
    return sum(np.kron(c, a.conj()) for c, a in zip(C, A))


def spectrum(T):
    lam, U = np.linalg.eigh(T)
    return lam[-1], U[:, -1] * np.sign(U[0, -1]), lam[-2] / lam[-1]


class Comparison(unittest.TestCase):
    def test_mixed_swaps(self):
        for n in (1, 2, 3):
            for a in (n, n + 1):
                d = n + 1
                R = exact_R(a, n, n, d)
                S = exact_R(a, n + 1, n + 1, d)
                self.assertEqual(swap(R, R)[:n], swap(R, S)[:n])
                self.assertEqual(swap(S, S)[:n], swap(R, S)[:n])
                # Purity has constant one in the plus limit.
                self.assertEqual(swap(R, S)[0], F(1))
        self.assertNotEqual(
            swap(exact_R(2, 1, 1, 6), exact_R(2, 1, 1, 6)),
            swap(exact_R(2, 2, 2, 6), exact_R(2, 2, 2, 6)),
        )

    def test_strip_rotated(self):
        # Test the complete matrix up to the precise reflection of indices.
        for q, x in [(0.6, 0.9), (0.8, 0.12), (0.28, 0.45)]:
            r = np.sqrt(1 - q * q)
            for m in (1, 2, 3, 4):
                C = columns(q, r, x, m)
                T = row(2 * m, q, r, x)

                def f(k):
                    return int(format(k, "0%db" % m)[::-1], 2)

                pi = [(f(a) << m) + b for a, b in product(range(1 << m), repeat=2)]
                np.testing.assert_allclose(
                    pair(C, C), T[np.ix_(pi, pi)], rtol=1e-13, atol=2e-14
                )

    def test_plus_power(self):
        for q, x in [(0.35, 0.9), (0.6, 0.125), (0.8, 0.02)]:
            r = np.sqrt(1 - q * q)
            for width, period in product(range(1, 7), [True, False]):
                T = row(width, q, r, x, period)
                lam, w, gap = spectrum(T)
                self.assertLessEqual(gap, x + 1e-13)
                for power in (1, 2, 3, 6):
                    trace = np.trace(np.linalg.matrix_power(T / lam, power))
                    self.assertLessEqual(1 - 1e-12, trace)
                    self.assertLessEqual(
                        np.log(trace), 2 * width * x**power / (1 - x) + 1e-12
                    )
                for m in (1, 2, 5, 7):
                    u = np.linalg.matrix_power(T, m)[:, 0]
                    self.assertLessEqual(
                        np.linalg.norm(u / np.linalg.norm(u) - w),
                        2 * np.sqrt(width) * x**m / (1 - x) + 1e-13,
                    )
                    if width % 2 == 0 and period and m < 4:
                        C = columns(q, r, x, m)
                        np.testing.assert_allclose(
                            u, trace_vec(C, width), rtol=1e-13, atol=1e-13
                        )

    def test_finite_overlap(self):
        # Complex, degenerate, singular, nilpotent and real trials.
        gen = np.random.default_rng(944)
        a = gen.normal(size=(2, 3, 3)) + 1j * gen.normal(size=(2, 3, 3))
        rankone = a.copy()
        rankone[:, 1:, :] = 0
        nil = np.array([[[0, 1j], [0, 0]], [[0, -2], [0, 0]]])
        cases = [
            a,
            rankone,
            nil,
            np.stack([np.eye(3), np.zeros((3, 3))]),
            np.array([[[1.0]], [[0.3]]]),
        ]
        L, small = 6, 2
        for q, x in [(0.6, 0.9), (0.8, 0.25), (0.15, 0.85)]:
            r = np.sqrt(1 - q * q)
            T = row(L, q, r, x, True)
            lam, w, _ = spectrum(T)
            for A in cases:
                D = len(A[0])
                A = A / np.sqrt(np.linalg.norm(pair(A, A), 2))
                psi = trace_vec(A, L)
                self.assertLessEqual(np.linalg.norm(psi), D + 1e-12)
                B = np.kron([[1.0, 0.0], [0.0, 0.0]], np.kron(A[0], A[0].conj()))
                z = q * A[0] + r * A[1]
                B += x * np.kron(np.outer([q, r], [q, r]), np.kron(z, z.conj()))
                for j in (1, 2, 4):
                    lb = (np.linalg.norm(B, 2) ** L / lam) ** j - D**2 * x**j
                    self.assertLessEqual(lb, abs(np.vdot(w, psi)) ** 2 + 1e-11)
                for m in (1, 2, 3):
                    C = columns(q, r, x, m)
                    Lambda, H, _ = spectrum(row(2 * m, q, r, x))
                    sig = np.linalg.svd(H.reshape(1 << m, 1 << m), compute_uv=False)
                    tail = np.sum(sig[D:] ** 2)
                    M = pair(C, A) / np.sqrt(Lambda)
                    R = M @ M.conj().T
                    top = np.linalg.norm(M, 2)
                    self.assertLessEqual(top**2, 1 - (1 - x) * tail + 1e-12)
                    vals = []
                    for n in [small, L]:
                        a1 = np.vdot(trace_vec(A, n), trace_vec(C, n)) / Lambda ** (
                            n / 2
                        )
                        a2 = np.trace(np.linalg.matrix_power(R, n // 2))
                        self.assertLess(abs(a1 - a2), 2e-11)
                        vals.append(a2.real)
                    self.assertLessEqual(vals[1], top ** (L - small) * vals[0] + 1e-11)
                    self.assertLessEqual(
                        vals[0], D * np.exp(2 * m * x**small / (1 - x)) + 1e-11
                    )
                    b = D * 2 * np.sqrt(L) * x**m / (1 - x) + D * np.exp(
                        2 * m * x**small / (1 - x)
                    ) * (1 - (1 - x) * tail) ** ((L - small) / 2)
                    self.assertLessEqual(abs(np.vdot(w, psi)), b + 1e-11)


if __name__ == "__main__":
    unittest.main()
