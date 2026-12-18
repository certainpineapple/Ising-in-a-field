"""Isotropic square Ising using five finite transfer traces with a common width.
Inputs are rational q=exp(-2K), X=exp(-2|H|), or decimal K,H with --couplings.
Python >=3.10. Local modules are projection_bounds and intervals.
"""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as F
from projection_bounds import row_transfer, orbits, ln_bounds
from intervals import decimal

# R_j has periods (m,0),(0,jm). D_j has (m,-m),(0,jm).
weights = {"D4": 4, "D2": -1, "D3": -2, "R2": 2, "R4": -2}


def traces(m, q, X):
    """Dictionary of reduced partition sums and their magnetizations."""
    if not (
        isinstance(m, int)
        and m >= 3
        and isinstance(q, F)
        and isinstance(X, F)
        and 0 < q < 1
        and 0 < X < 1
    ):
        raise ValueError("Use width>=3 and rational q,X strictly between 0 and 1")
    axial, diag, den = row_transfer(m, q, X)
    # Also record the ordinary square for comparisons, at no extra transfer cost.
    pairs = {k: [0, 0] for k in ("R1", *weights)}
    for state, mult in orbits(m):
        start = [0] * (1 << m)
        start[state] = 1
        for name, step in (("R", axial), ("D", diag)):
            v = start
            for j in range(1, 5):
                for _ in range(m):
                    v = step(v)
                key = name + str(j)
                if key in pairs:
                    z = mult * v[state]
                    pairs[key][0] += z
                    pairs[key][1] += z * (m - 2 * state.bit_count())
    return {
        k: (F(z, den ** (int(k[1]) * m)), F(u, m * z)) for k, (z, u) in pairs.items()
    }


def first_coefficient(m, q):
    """Positive magnitude of [X^(3m)](p - J_m)."""
    y = q * q
    return (y * (1 - y)) ** (3 * m) * (4 + F(4, 3 * m) + 2 * (m - 1) ** 2 * (1 - y) / y)


def evaluate(m, q, X, raw, bits=95):
    """Intersect rational enclosures. All widths and argument reductions are exact."""
    N = m * m
    d = 3 * m
    jlo, jhi = ln_bounds(1 / (q * q * X), bits)
    jlo, jhi = jlo / 2, jhi / 2
    mj = F(0)
    logz = {}
    for k, (z, mag) in raw.items():
        n = N * int(k[1])
        l, h = ln_bounds(z, bits)
        logz[k] = (l / n, h / n)
        if k in weights:
            w = weights[k]
            jlo += w * (l if w > 0 else h) / n
            jhi += w * (h if w > 0 else l) / n
            mj += w * mag
    # Separate intervals obtained from matching before the first unknown term
    # and from the known coefficient at that term.
    c = first_coefficient(m, q)
    t = X**d
    alpha = F(d, 12) * c
    assert 0 < alpha < 1
    r = t * (alpha + X) / (1 + alpha * X)
    ep = 12 * r / (d * (1 + r))
    lo = jlo - ep
    hi = jhi + ep
    posm = 4 * raw["D4"][1] + 2 * raw["R2"][1]
    minusm = raw["D2"][1] + 2 * raw["D3"][1] + 2 * raw["R4"][1]
    a = t * (alpha - X) / (1 - alpha * X)

    def recover(g):
        return posm * ((1 - g) / (1 + g)) ** 2 - minusm

    ml, mh = recover(r), recover(a)
    # Direct Schwarz bound and first-coefficient corrected logarithmic tails.
    M0 = 24 * r / (1 + r) ** 2
    tail = 12 * t * X / (1 - X)
    lo = max(lo, jlo + c * t - tail / (d + 1))
    hi = min(hi, jhi + c * t + tail / (d + 1))
    ml = max(ml, mj - M0, mj - 2 * d * c * t - 2 * tail, F(0))
    mh = min(mh, mj + M0, mj - 2 * d * c * t + 2 * tail, F(1))
    # R1, D2 and the remaining finite tori dominate p and have lower magnetization.
    base_lower, base_upper = ln_bounds(1 / (q * q * X), bits)
    hi = min(hi, base_upper / 2 + min(p[1] for p in logz.values()))
    ml = max(ml, max(mu for z, mu in raw.values()))
    # D2 matches the plane to order 2m-1, with no sign assumption on J_m.
    z = X ** (2 * m)
    lo = max(lo, base_lower / 2 + logz["D2"][0] - z / (m * (1 + z)))
    mh = min(mh, raw["D2"][1] + 4 * z / (1 + z) ** 2)
    assert lo <= hi and ml <= mh
    return {"p": (lo, hi), "M": (ml, mh), "J": (jlo, jhi), "J_H": (mj, mj)}


def bounds(m, q, X, negative=False, bits=95):
    ans = evaluate(m, q, X, traces(m, q, X), bits)
    if negative:
        for k in ("M", "J_H"):
            a, b = ans[k]
            ans[k] = -b, -a
    return ans


def from_couplings(m, K, H, bits=95):
    """Enclose original physical observables for finite decimal inputs by GKS."""
    K, H = Decimal(str(K)), Decimal(str(H))
    if not (K.is_finite() and H.is_finite() and K > 0 and H != 0):
        raise ValueError("Use finite K>0, H!=0")
    with localcontext() as ctx:
        ctx.prec = max(
            bits * 31 // 100 + 8,
            len(K.as_tuple().digits) + 3,
            len(H.as_tuple().digits) + 3,
        )
        while True:
            q = (-2 * K).exp()
            x = (-2 * H.copy_abs()).exp()
            if not q or not x:
                raise ValueError("Exponential underflow. Use rational input")
            if (
                0 < q.next_minus()
                and q.next_plus() < 1
                and 0 < x.next_minus()
                and x.next_plus() < 1
            ):
                break
            ctx.prec *= 2
        low = bounds(m, F(q.next_plus()), F(x.next_plus()), bits=bits)
        high = bounds(m, F(q.next_minus()), F(x.next_minus()), bits=bits)
    ans = {key: (low[key][0], high[key][1]) for key in ("p", "M")}
    if H < 0:
        a, b = ans["M"]
        ans["M"] = -b, -a
    return ans


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("q")
    parser.add_argument("X")
    parser.add_argument("--negative", action="store_true")
    parser.add_argument("--couplings", action="store_true")
    parser.add_argument("--places", type=int, default=18)
    a = parser.parse_args()
    if a.places < 1 or a.m < 3:
        parser.error("Use width>=3 and positive precision")
    if a.couplings and a.negative:
        parser.error("Give the sign in H when using decimal couplings")
    bit = 4 * a.places + 15
    if a.couplings:
        ans = from_couplings(a.m, a.q, a.X, bit)
    else:
        ans = bounds(a.m, F(a.q), F(a.X), negative=a.negative, bits=bit)
    for k in ("p", "M"):
        l, h = ans[k]
        print(
            k,
            "in",
            "[" + decimal(l, a.places, False) + ", " + decimal(h, a.places, True) + "]",
        )
