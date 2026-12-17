"""Independent finite checks of local trials, rank tails and center folding."""

from fractions import Fraction as F
from itertools import product
import unittest, json
from pathlib import Path
import numpy as np
from test_rows import dense, explicit
import corner_cb as cb
import corner_construct as cc
from corner_verify import trial_poly, verify, witnesses
from corner_magnetic import from_upper_pressure, magnetic
from corner_doubling import row, floats

V = np.array([[1.0, 0.6], [0.0, 0.8]])
X = 0.9


def conj(A):
    return A.conj().swapaxes(-2, -1)


def vec(A, z):
    return z[0] * A[0] + z[1] * A[1]


def increase(A):
    return np.array(
        [
            sum(
                X**s * V[i, s] * np.kron(np.outer(v, v), vec(A, v))
                for s, v in enumerate(V.T)
            )
            for i in range(2)
        ]
    )


def psivec(A, m):
    out = []
    for t in range(1 << (2 * m)):
        B = np.eye(A.shape[1])
        for i in range(2 * m):
            z = A[(t >> i) & 1]
            B = B @ (z if i % 2 == 0 else conj(z))
        out.append(np.trace(B))
    return np.array(out)


def layer(A, Y):
    return sum(c @ Y @ conj(c) for c in A)


def Wdef(A):
    return sum(
        X**s * np.kron(np.outer(v, np.eye(2)[s]), vec(A, v)) for s, v in enumerate(V.T)
    )


def identity(n):
    return np.eye(1 << n)


def kronlist(ops):
    M = np.ones((1, 1))
    for a in ops:
        M = np.kron(M, a)
    return M


def factors(n, j, k, A):
    """Construct L_j, R_j directly from diagonal site and bond weights."""
    d = len(A[0])
    a, b = k - j, k + j - 2  # zero based
    sig = np.array(list(product((0, 1), repeat=n)))

    def U(first, last, M):
        return kronlist(
            [M if first <= i <= last else np.eye(2) for i in range(n)] + [np.eye(d)]
        )

    def G(first, last):
        w = np.ones(1 << n)
        for i in range(first, last + 1):
            w *= X ** sig[:, i]
            if i < n - 1:
                w *= 0.6 ** (sig[:, i] ^ sig[:, i + 1])
        return np.diag(np.repeat(w, d))

    bottom = np.kron(
        identity(n - 1),
        sum(np.kron(np.diag(np.eye(2)[s]), vec(A, V[:, s])) for s in range(2)),
    )
    left = U(a, b + 1, V) @ G(a, b) @ U(a + 1, b, V.T)
    right = U(b + 2, n - 1, V) @ G(b + 1, n - 1) @ bottom @ U(b + 1, n - 1, V.T)
    return left, right


class GapTests(unittest.TestCase):
    def setUp(self):
        self.gen = np.random.default_rng(329)
        self.A = self.rand((2, 2, 2)) / 2
        self.A[1, 0, :] = 0
        self.A[1, 1, :] = 0  # singular bottom
        self.B = self.rand((2, 2, 2)) / 2

    def rand(self, shape):
        return self.gen.normal(size=shape) + 1j * self.gen.normal(size=shape)

    def test_triangle(self):
        for w in witnesses():
            a, b, c = trial_poly(w)
            x = F(w["X"])
            self.assertGreaterEqual(a * c, b * b)
            z = a + 2 * b * x + c * x * x
            if a >= c:
                lo, hi = magnetic((a, b, c), x, z)
                self.assertLessEqual(lo, (a - c * x * x) / z)
                self.assertGreaterEqual(hi, (a - c * x * x) / z)
        # The pressure bound is an external input, verified on the strip.
        w = json.loads(
            (
                Path(__file__).resolve().parents[1] / "data/corner_magnetic_trials.json"
            ).read_text(encoding="utf8")
        )[-1]
        lo, hi = from_upper_pressure(w, F("0.7682765578143994586025"))
        self.assertLess(hi - lo, F(424, 10**12))
        self.assertGreater(verify(w), F("0.76827655781439945859509"))

    def test_known_analytic_curve(self):
        # Independent spins, Y(v)=v+2. Test all tangent cases at once.
        for x in (F(1, 10), F(3, 5), F(9, 10)):
            for a, b in product((F(0), F(1, 3), F(1)), repeat=2):
                for sign in (-1, 1):
                    l, h = magnetic((a * a, sign * a * b, b * b), x, (1 + x) ** 2)
                    self.assertLessEqual(l, (1 - x) / (1 + x))
                    self.assertGreaterEqual(h, (1 - x) / (1 + x))

    def test_strict_extension(self):
        # Test unrestricted and rank-deficient irreducible tuples.
        p = np.array([1.0, 0.0])
        u = np.array([0.4, 0.9])
        M = np.array([np.outer(p, p), np.outer(u, u)])
        special = np.array([M[0], (M[1] - 0.6 * M[0]) / 0.8])
        for A in (self.B, special, np.array([[[1.0]], [[0.0]]])):
            n = len(A[0])
            E, B = cb.matrices(A, 0.6, 0.8, X)
            S = np.linalg.svd(E)[0][:, 0].reshape(n, n)
            L = np.hstack([conj(a) @ S for a in A])
            ker = conj(np.linalg.svd(L, full_matrices=True)[2][n:])
            ratio = np.linalg.norm(B, 2) / np.linalg.norm(E, 2)
            improved = []
            for b in ker.T:
                self.assertLess(np.linalg.norm(L @ b), 1e-12)
                c = np.concatenate([A, 1e-3 * b.reshape(2, n, 1)], axis=2)
                E2 = sum(np.kron(t, t.conj()) for t in c)
                B2 = sum(
                    X**s * np.kron(np.outer(v, v), np.kron(vec(c, v), vec(c, v).conj()))
                    for s, v in enumerate(V.T)
                )
                improved.append(np.linalg.norm(B2, 2) / np.linalg.norm(E2, 2))
            self.assertGreater(max(improved), ratio + 1e-11)

    def test_layers_and_mixed(self):
        for A in (self.A, self.B):
            Y = np.asarray(dense(4, 0.6, 0.8, X, True), dtype=float)
            psi = psivec(A, 2)
            C = A.copy()
            ref = psi
            z = []
            for j in range(4):
                np.testing.assert_allclose(psivec(C, 2), ref, atol=1e-9)
                mixed = sum(np.kron(a, b.conj()) for a, b in zip(C, A))
                z.append(np.linalg.norm(mixed, 2))
                self.assertAlmostEqual(
                    np.trace(np.linalg.matrix_power(mixed @ conj(mixed), 2)).real,
                    np.vdot(psi, ref).real,
                    places=8,
                )
                C = increase(C)
                ref = Y @ ref
            self.assertTrue(
                all(z[j] ** 2 <= z[j - 1] * z[j + 1] + 1e-10 for j in (1, 2))
            )

    def test_factors(self):
        for A in (self.A, self.B, conj(self.B)):
            layers = [A]
            for _ in range(4):
                layers.append(increase(layers[-1]))
            for k in (1, 2):
                n = 2 * k
                d = (1 << n) * len(A[0])
                G, L, R = np.eye(d), np.eye(d), np.eye(d)
                for j in range(1, k + 1):
                    W = np.kron(identity(k - j), Wdef(layers[k + j - 1]))
                    local, rest = factors(n, j, k, A)
                    np.testing.assert_allclose(W, local @ rest, atol=2e-12)
                    np.testing.assert_allclose(rest @ L, L @ rest, atol=2e-12)
                    G, L, R = W @ G, local @ L, rest @ R
                np.testing.assert_allclose(G, L @ R, atol=2e-12)
                self.assertLessEqual(np.linalg.cond(L), (4 / 0.54) ** (k * k))
                eye = identity(k)
                size = d // (1 << k)
                np.testing.assert_allclose(R, np.kron(eye, R[:size, :size]), atol=2e-12)

    def test_replica_comparison(self):
        for A in (self.A, self.B):
            for m in (1, 2, 3):
                C = A
                for _ in range(m - 1):
                    C = increase(C)
                Z = self.rand((2 * len(C[0]), 3))
                P = Z @ conj(Z)
                for old, new in product((False, True), repeat=2):
                    D = conj(C) if new else C
                    U = layer(increase(conj(C) if old else C), P)
                    G = layer(increase(D), U)
                    z = len(C[0])
                    tr = lambda R: R[:z, :z] + R[z:, z:]
                    W = Wdef(D)
                    J = W @ np.kron(np.eye(2), tr(U)) @ conj(W)
                    T = layer(D, tr(U))
                    for R, S in (
                        (G, 0.4 * 0.36 / 4 * J),
                        (1.6 * J, G),
                        (tr(G), 0.4**3 * 0.36 * 0.81 / 1.6 * T),
                        (1.6**2 * T, tr(G)),
                    ):
                        self.assertGreaterEqual(np.linalg.eigvalsh(R - S)[0], -1e-9)

    def test_folded_center(self):
        for m in (1, 2, 3):
            n = 1 << m
            C = self.rand((n, 2, n))
            C /= np.linalg.norm(C)
            A = cc.balanced_center(C)
            E, B = cb.matrices(A, 0.6, 0.8, X)
            self.assertAlmostEqual(np.linalg.norm(E, 2), 1.0, places=10)
            T = np.asarray(dense(2 * m + 1, 0.6, 0.8, X), dtype=float)
            T0 = np.asarray(dense(2 * m, 0.6, 0.8, X), dtype=float)
            psi = C.flatten()
            quotient = np.vdot(psi, T @ psi).real / np.linalg.norm(T0, 2)
            self.assertLessEqual(quotient, np.linalg.norm(B, 2) + 1e-11)

    def test_columns(self):
        T = row(5, F(3, 5), F(4, 5), F(9, 10))
        A = np.asarray(explicit(T), dtype=float)
        target = A @ A
        Y = cc.mpo_sweep([cc.square_core(a) for a in floats(T)], 16)
        v, before, after = cc.column(Y, floats(T))
        self.assertAlmostEqual(
            before,
            np.trace(target.T @ A @ target) / np.linalg.norm(target) ** 2,
            places=10,
        )
        self.assertGreaterEqual(after, before - 1e-12)
        ratios = np.diag(target.T @ A @ target) / np.diag(target.T @ target)
        self.assertLess(np.min(abs(ratios - after)), 1e-10)
        self.assertAlmostEqual(np.linalg.norm(cc.center_core(v)), 1.0, places=11)


if __name__ == "__main__":
    unittest.main()
