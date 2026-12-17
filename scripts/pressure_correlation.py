"""Rational checks of the pressure factor in two-point functions. x = sech(h)^2, q = exp(-2K)."""

from fractions import Fraction as F
from math import comb
from itertools import combinations
from pressure_inverse import series_table, times, add
from matching_moments import moments


def exponential(a):
    if a[0]:
        raise ValueError("exponent constant")
    out = [F(1)]
    for j in range(1, len(a)):
        out.append(sum(k * a[k] * out[j - k] for k in range(1, j + 1)) / j)
    return out


def quotient(a, b):
    if b[0] != 1:
        raise ValueError("denominator constant")
    out = []
    for j, c in enumerate(a):
        out.append(c - sum(out[j - k] * b[k] for k in range(1, min(len(b), j + 1))))
    return out


def reduce_correlation(U, A, q, r, s):
    d = abs(r) + abs(s)
    n = len(U) - 1
    if n <= d or any(U[: d + 1]):
        raise ArithmeticError(("valuation", r, s))
    c = q**3 * (1 - q)
    alpha = q * q * (1 - q * q)
    expo = [-2 * (d + 1) * a for a in A]
    expo[1] -= (d + 2) * c
    W = times(U[d + 1 :], exponential(expo[: n - d]))[: n - d]
    if min(W) < 0 or W[0] != q**4 * comb(d, abs(r)) * (alpha / 4) ** d:
        raise ArithmeticError(("residual", q, r, s, W))
    return W


def derivatives(q, n=46):
    q = F(q)
    if not 0 < q < 1 or not 2 <= n <= 46:
        raise ValueError("input")
    alpha = q * q * (1 - q * q)
    c = q**3 * (1 - q)
    f = moments(q, n)
    A = [F(0)] + [f[j] / (2 * j) for j in range(1, n + 1)]
    U0 = add([1], times([1, -1], times(f, f))[: n + 1], -1)
    # L=1-<sigma_i sigma_j>=1/2 d_K A for nearest neighbours.
    rows = series_table()
    da = [
        sum(-4 * l * coef * q ** (2 * l) for l, coef in enumerate(a))
        for a in rows[: n + 1]
    ]
    L = [F(0)] + [
        -sum(comb(2 * j, j + k) * da[k] for k in range(1, j + 1)) / (2 * j * 4**j)
        for j in range(1, n + 1)
    ]
    U1 = add(U0, L, -1)
    W0 = reduce_correlation(U0, A, q, 0, 0)
    W1 = reduce_correlation(U1, A, q, 1, 0)
    chi = [F(0)] + [(2 * j - 1) * f[j - 1] - 2 * j * f[j] for j in range(1, n + 1)]
    rhs = list(U0)
    for d in range(1, n):
        expo = [2 * (d + 1) * a for a in A[: n - d]]
        if len(expo) > 1:
            expo[1] += (d + 2) * c
        weight = q**4 * 4 * (2**d - 1) * (alpha / 4) ** d
        rhs = add(rhs, [0] * (d + 1) + exponential(expo), weight)
    slack = add(chi, rhs, -1)
    if min(slack) < 0 or any(slack[:3]):
        raise ArithmeticError(("susceptibility", q, slack))
    return A, U0, U1, W0, W1, slack


def small_torus(q=F(2, 5), n=4):
    """Enumerate every set of up to n negative spins on a (2n)-square torus.
    Count the two point functions for each shortest-path endpoint of d<n.
    Order n key: any connected support of <=n sites cannot close a winding cycle.
    If d is large, a second path to a translated endpoint may be short too.
    A torus of side 2*n avoids this endpoint ambiguity.
    """
    q = F(q)
    if not 2 <= n <= 4 or not 0 < q < 1:
        raise ValueError("small torus only")
    L = 2 * n
    verts = list(range(L * L))
    neigh = []
    for v in verts:
        a, b = divmod(v, L)
        neigh.append(
            {
                ((a + 1) % L) * L + b,
                a * L + (b + 1) % L,
                ((a - 1) % L) * L + b,
                a * L + (b - 1) % L,
            }
        )
    offsets = {(r, s): L * r + s for r in range(n) for s in range(r + 1) if r + s < n}
    both = {v: [F(0)] * (n + 1) for v in offsets}
    zz = [F(1)] + [F(0)] * n
    # Use translation symmetry to anchor one flipped site at the origin.
    for j in range(1, n + 1):
        for rest in combinations(verts[1:], j - 1):
            S = set(rest) | {0}
            wt = q ** sum(len(neigh[a] - S) for a in S)
            zz[j] += wt * L * L / j
            for key, v in offsets.items():
                if v in S:
                    both[key][j] += wt

    # [x^i] X^j by Lagrange inversion, X=e^(-2h).
    def change(a):
        return [a[0]] + [
            sum(j * comb(2 * i, i - j) * a[j] for j in range(1, i + 1)) / (i * 4**i)
            for i in range(1, n + 1)
        ]

    pminus = quotient(both[0, 0], zz)
    square = times(pminus, pminus)[: n + 1]
    f = quotient(
        change(add([1], pminus, -2)),
        [F(1)] + [-F(comb(2 * j, j), (2 * j - 1) * 4**j) for j in range(1, n + 1)],
    )
    A = [F(0)] + [f[j] / (2 * j) for j in range(1, n + 1)]
    U = {}
    for key, row in both.items():
        U[key] = [4 * v for v in change(add(quotient(row, zz), square, -1))]
        reduce_correlation(U[key], A, q, *key)
    return A, U


if __name__ == "__main__":
    for q in [F(1, 10), F(2, 5), F(1, 2), F(9, 10)]:
        A, U0, U1, W0, W1, slack = derivatives(q)
        print(
            q,
            "orders",
            len(A) - 1,
            "W0 W1 chi positive entries",
            [sum(v > 0 for v in r) for r in (W0, W1, slack)],
        )
        B, raw = small_torus(q)
        if B != A[:5] or raw[0, 0] != U0[:5] or raw[1, 0] != U1[:5]:
            raise ArithmeticError("torus cross-check")
        print("direct endpoints", len(raw), "matched onsite and nearest series")
