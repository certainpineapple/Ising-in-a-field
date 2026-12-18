"""Explicit directional inverse correlation length and cylinder bounds.

Numerical evaluation for moderate parameters. The exact enclosure factors are
also available by passing Fractions for U and V to cylinder_error().
"""

import math
from itertools import product


def beta(c, x):
    return math.asinh(math.sinh(x) / c)


def axis(K, H):
    """Isotropic axial bound alpha and optimal split x,H-x."""
    if not (K > 0 and H > 0):
        raise ValueError("positive K,H required")
    q, r = math.exp(-2 * K), math.sqrt(-math.expm1(-4 * K))
    if math.cosh(H) <= max(q / r, r / q):
        return 2 * beta(min(q, r), H), H if q < r else 0.0
    return (
        2 * math.acosh(math.cosh(H) / (q * r) - 1),
        math.atanh((r * math.cosh(H) - q) / (r * math.sinh(H))),
    )


def allocate(H, k, choices):
    """Maximize k*(H-sum x_i)+sum l_i beta(c_i,x_i) for l_i<=k."""

    def shares(slope):
        def share(l, c):
            if l <= c * slope:
                return 0.0
            if slope <= l:
                return H
            return min(
                H,
                math.asinh(
                    math.sqrt((l * l - c * c * slope * slope) / (slope * slope - l * l))
                ),
            )

        return [share(l, c) for l, c in choices]

    lo, hi = k, max([k] + [l / c for l, c in choices])
    if sum(shares(lo)) > H:
        for _ in range(70):
            p = (lo + hi) / 2
            if sum(shares(p)) > H:
                lo = p
            else:
                hi = p
    else:
        hi = lo
    x = shares(hi)
    if sum(x) < H and any(l == k for l, c in choices):
        # At a nearly horizontal tangent one argument can round to zero.
        j = next(i for i, (l, c) in enumerate(choices) if l == k)
        x[j] += H - sum(x)
    return k * (H - sum(x)) + sum(l * beta(c, t) for t, (l, c) in zip(x, choices))


def direction(Kx, Ky, H, a, b):
    if min(Kx, Ky, H) <= 0 or (a == 0 and b == 0):
        raise ValueError("positive parameters and nonzero direction required")
    A, B = abs(a), abs(b)
    opts = [
        [(m, math.exp(-2 * K)), (n, math.sqrt(-math.expm1(-4 * K)))]
        for m, n, K in ((B, A, Kx), (A, B, Ky))
    ]
    return 2 * max(allocate(H, A + B, choice) for choice in product(*opts))


def cylinder_error(m, U, V):
    if m < 3 or not (0 < U <= 1 and 0 < V <= 1 and U * V < 1):
        raise ValueError("m>=3 and a positive total field required")
    a = 2 * (U * V) ** m
    return a / (m * (1 - min(U, V))), 2 * a / (1 - U) if U < 1 else math.inf


def cylinder(K, H, m, x=None):
    if x is None:
        x = axis(K, H)[1]
    if x < 0 or x > H:
        raise ValueError("0<=x<=H required")
    q, r = math.exp(-2 * K), math.sqrt(-math.expm1(-4 * K))
    return cylinder_error(m, math.exp(-2 * beta(q, x)), math.exp(-2 * beta(r, H - x)))


if __name__ == "__main__":
    from cylinder_check import spectrum

    for K, H in (
        (0.5 * math.log(2), 0.5 * math.log(2)),
        (0.25 * math.log(2), 1),
        (0.5, 2),
        (1.0, 0.4),
    ):
        q, r = math.exp(-2 * K), math.sqrt(-math.expm1(-4 * K))
        alpha, x = axis(K, H)
        print(
            "K,H",
            K,
            H,
            "chain,bond,combined",
            2 * beta(q, H),
            2 * beta(r, H),
            alpha,
            "split",
            x,
            H - x,
            "diag",
            direction(K, K, H, 1, 1),
        )
        print("m=6 bounds", cylinder(K, H, 6), "width 12 mass", spectrum(12, K, H)[-1])
