"""Single square torus bounds for the infinite plane. q=exp(-2K), X=exp(-2|H|).
All interval calculations use rational numbers, including the two suppression factors.
"""

from fractions import Fraction as F
from inverse_zero import zero_field
from intervals import ln_bounds, decimal, row_transfer
from projection_bounds import orbits


def partition(m, n, q, X):
    if min(m, n) < 3 or not (0 < q < 1 and 0 < X <= 1):
        raise ValueError("dimensions or parameters")
    width, height = sorted((m, n))
    axial, _, denom = row_transfer(width, F(q), F(X))
    Z = A = 0
    for s, mult in orbits(width):
        vec = [0] * (1 << width)
        vec[s] = 1
        for _ in range(height):
            vec = axial(vec)
        Z += mult * vec[s]
        A += mult * vec[s] * (width - 2 * s.bit_count())
    return F(Z, denom**height), F(A, width * Z)


def unit_root(a, n, bits=84):
    """Adjacent dyadic bounds on an nth root in [0,1]."""
    if not 0 <= a <= 1 or n < 1:
        raise ValueError("root")
    p = a.numerator << (bits * n)
    d = a.denominator
    lo, hi = 0, 1 << bits
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if d * mid**n <= p:
            lo = mid
        else:
            hi = mid
    return F(lo, 1 << bits), F(hi, 1 << bits)


def bounds(L, q, X, subdiv=4):
    q, X = F(q), F(X)
    if not (L >= 3 and 0 < q < 1 and 0 < X < 1 and subdiv >= 1):
        raise ValueError("input")
    V = L**2
    Z, M = partition(L, L, q, X)
    Z0, _ = partition(L, L, q, F(1))
    a, b = ln_bounds(Z)
    ground = ln_bounds(q * q * X)
    p = a / V - ground[1] / 2, b / V - ground[0] / 2
    alpha = q * q * (1 - q * q)
    ln3 = ln_bounds(3)
    J0 = zero_field(q * q, terms=8192)[0]
    E0 = ln_bounds(Z0)[1] / V - ln_bounds(J0)[0]
    C = min(F(1, V), E0 / ln3[0])
    if C <= 0:
        raise ArithmeticError("zero-field estimate")

    def suppression(Zh, w):
        # exp(-2L*delta_L) = [w^(L^2) (Z0/Zh)^2]^(1/L)
        return unit_root(w**V * (Z0 / Zh) ** 2, L)[1]

    r = suppression(Z, X)
    bL = (alpha * X) ** L * unit_root(1 / Z**2, L)[0]
    lower = (2 * ln_bounds(1 + 2 * L * bL)[0] + ln_bounds(1 + 4 * L * bL)[0]) / (4 * V)
    upper = C * ln_bounds(1 + 2 * r)[1]
    if lower > upper:
        raise ArithmeticError("inverted pressure bounds")
    dlow = 4 * L * M * lower / (3 * ln3[1])
    t = (1 - X) / (1 + X)
    dhigh = 1 - M
    for j in range(1, subdiv + 1):
        w = X + (1 - X) * j / subdiv
        y = w * (1 + X) ** 2 / (X * (1 + w) ** 2)
        dz = ln_bounds(y)[0]
        if dz <= 0:
            continue
        Zh = Z0 if w == 1 else partition(L, L, q, w)[0]
        dhigh = min(dhigh, 4 * t * C * suppression(Zh, w) / (F(271828, 100000) * dz))
    if dlow > dhigh:
        raise ArithmeticError("inverted magnetization bounds")
    return {
        "p": (p[0] - upper, p[1] - lower),
        "M": (M + dlow, M + dhigh),
        "p_L-p": (lower, upper),
        "M-M_L": (dlow, dhigh),
        "p_L": p,
        "M_L": (M, M),
    }


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--L", type=int, default=5)
    ap.add_argument("--q", type=F, default=F(2, 5))
    ap.add_argument("--X", type=F, default=F(1, 4))
    ap.add_argument("--subdiv", type=int, default=4)
    a = ap.parse_args()
    for name, (l, u) in bounds(a.L, a.q, a.X, a.subdiv).items():
        print(name, decimal(l, 14, False), decimal(u, 14, True), "width", float(u - l))
