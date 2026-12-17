"""Standalone square-lattice bounds from positive local growth.

Input either K,H (dimensionless, rational or decimal), or q=e^(-2K) and
X=e^(-2|H|). The default order is deliberately small. No tables are read.
"""

from fractions import Fraction as Q
from math import comb
from local_growth import Growth
from fold_field import enforce
from spectral_region import tighten
from intervals import ln_bounds, decimal
from majority_envelope import improve, ground_factor


def grid(a, b, bits):
    B = 1 << bits
    return Q((a * B) // 1, B), -Q((-b * B) // 1, B)


def expneg(z, bits):
    """Enclose exp(-z) by alternating Taylor bounds, then dyadic squaring."""
    z = Q(z)
    if z < 0:
        raise ValueError("negative z")
    if z > bits:
        return Q(0), Q(1, 1 << bits)
    j = 0
    while z > 1:
        z /= 2
        j += 1
    a = b = term = Q(1)
    n = 0
    while True:
        n += 1
        term *= -z / n
        if n % 2:
            a = b + term
            if b - a <= Q(1, 1 << (bits + j + 4)):
                break
        else:
            b = a + term
    a, b = grid(a, b, bits + j + 4)
    for i in range(j):
        a, b = grid(a * a, b * b, bits + j + 4)
    return grid(a, b, bits)


def atom_lower(q, bits):
    if not q < 1:
        return Q(0)
    z = 1 - (2 * q / (1 - q * q)) ** 4
    if z <= 0:
        return Q(0)
    lo, hi = 0, 1 << bits
    target = z.numerator << (8 * bits)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**8 * z.denominator <= target:
            lo = mid
        else:
            hi = mid
    return Q(lo, 1 << bits)


def calculate(q, X, n, bits, with_chi=False):
    """Return M, p-2K-h, and d[0:n+1] for a specified (q,X) corner."""
    t = (1 - X) / (1 + X)
    x = 1 - t * t
    g = Growth(q)
    f = g.F(n)
    d = tuple(c * Q(4**j, comb(2 * j, j)) for j, c in enumerate(f))
    if any(u < v for u, v in zip(d, d[1:])) or min(d) < 0:
        raise ArithmeticError("moment ordering")
    m = t
    prob = t
    used = val = Q(0)
    for j in range(1, n + 1):
        term = Q(comb(2 * j, j), 4**j) * x**j
        m += t * term * d[j]
        prob += t * term
        used += term / (2 * j)
        val += (1 - d[j]) * term / (2 * j)
    low = atom_lower(q, bits)
    a, b = grid(*ln_bounds(1 + X, bits + 4), bits)
    if not 0 <= low <= d[-1] <= 1 or prob > 1 or used > b:
        raise ArithmeticError("endpoint")
    magnetic = m + (1 - prob) * low, m + (1 - prob) * d[-1]
    residual = val + (1 - d[-1]) * max(Q(0), a - used), val + (1 - low) * (b - used)
    magnetic, residual, tail = improve(
        q,
        t,
        d,
        low,
        val,
        (max(Q(0), a - used), b - used),
        1 - prob,
        magnetic,
        residual,
        bits,
    )
    g.root.cache_clear()
    g.bond.cache_clear()
    g.weight.cache_clear()
    if with_chi:
        return magnetic, residual, d, tail
    return magnetic, residual, d


def enclose(qs, Xs, ground, n, bits):
    q0, q1 = qs
    X0, X1 = Xs
    if n < 1 or not (0 <= q0 <= q1 <= 1 and 0 <= X0 <= X1 <= 1):
        raise ValueError("parameters")
    if X1 >= 1:
        raise ValueError("increase --bits to separate the field from zero")
    first = calculate(q0, X0, n, bits, True)
    upper_m, lower_p, high_d, tail0 = first
    lower_m, upper_p, low_d, tail1 = (
        first if (q0, X0) == (q1, X1) else calculate(q1, X1, n, bits, True)
    )
    x0, x1 = (4 * w / (1 + w) ** 2 for w in (X0, X1))
    t = (1 - X1) / (1 + X1)
    chi0 = chi1 = Q(0)
    for j in range(1, n + 1):
        a = (2 * j - 1) * Q(comb(2 * j - 2, j - 1), 4 ** (j - 1))
        chi0 += a * x0**j * max(Q(0), low_d[j - 1] - high_d[j])
        chi1 += a * x1**j * (high_d[j - 1] - low_d[j])
    # For j>=n+1 the sequence (2j-1)b_(j-1) x^j is either decreasing
    # or it is bounded by 2 sqrt(j/3) exp(-j t^2) <= 1/(2t).
    cap = 1 / (2 * t)
    if (2 * n + 3) * x1 <= 2 * n + 2:
        cap = (2 * n + 1) * Q(comb(2 * n, n), 4**n) * x1 ** (n + 1)
    rest = (high_d[-1] - atom_lower(q1, bits)) * cap
    if tail0 is not None and tail1 is not None:
        # Abel summation leaves just one endpoint with the opposite sign.
        diff = high_d[-1] - low_d[-1]
        chi0 += max(Q(0), tail0[0] - diff * tail0[2])
        rest = min(rest, tail1[1] + diff * tail1[2])
    chi1 += rest
    data = dict(
        p=(ground[0] + lower_p[0], ground[1] + upper_p[1]),
        M=(lower_m[0], upper_m[1]),
        chi=(chi0, chi1),
    )
    if not all(l <= u for l, u in data.values()):
        raise ArithmeticError("reversed interval")
    enforce(data, low_d, high_d, Xs, ground)
    return tighten(data, high_d, q0, q1, X0, X1)


def refine(data, qs, H, bits):
    # A zero-field pressure anchor and the secant slopes from concavity.
    q0, q1 = qs
    if not 0 < q0 <= q1 < 1 or H[0] <= 0:
        return data
    # p(K,0) is increasing in K, i.e. decreasing in q.
    floors = []
    for q in (q1, q0):
        j0, j1 = ground_factor(q, bits)
        floors.append((ln_bounds(j0 / q, bits)[0], ln_bounds(j1 / q, bits)[1]))
    m0 = atom_lower(q1, bits)
    ml, mh = data["M"]
    a, b = data["p"]
    data["p"] = (
        max(a, floors[0][0] + H[0] * (m0 + ml) / 2),
        min(b, floors[1][1] + H[1] * mh),
    )
    a, b = data["chi"]
    data["chi"] = a, min(b, (mh - m0) / H[0])
    if not all(l <= u for l, u in data.values()):
        raise ArithmeticError("zero-field anchor")
    return data


def KH(K, H, n=4, bits=88):
    K, H = Q(K), Q(H)
    if K <= 0 or not H or bits < 16:
        raise ValueError("K>0, nonzero H and bits>=16 required")
    g = 2 * K + abs(H)
    bits = max(bits, H.denominator.bit_length() - abs(H.numerator).bit_length() + 12)
    qs = expneg(2 * K, bits)
    data = enclose(qs, expneg(2 * abs(H), bits), (g, g), n, bits)
    data = refine(data, qs, (abs(H), abs(H)), bits)
    if H < 0:
        lo, hi = data["M"]
        data["M"] = -hi, -lo
    return data


def qX(q, X, n=4, bits=88):
    q, X = Q(q), Q(X)
    if not 0 < q < 1 or not 0 < X < 1 or bits < 16:
        raise ValueError("q,X in (0,1) and bits>=16 required")
    lo, hi = grid(*ln_bounds(q * q * X, bits + 4), bits)
    data = enclose((q, q), (X, X), (-hi / 2, -lo / 2), n, bits)
    a, b = ln_bounds(X, bits)
    return refine(data, (q, q), (-b / 2, -a / 2), bits)


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--K", type=Q)
    ap.add_argument("--H", type=Q)
    ap.add_argument("--q", type=Q)
    ap.add_argument("--X", type=Q)
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--bits", type=int, default=88)
    ap.add_argument("--places", type=int, default=14)
    args = ap.parse_args()
    if args.n < 1 or args.places < 0:
        ap.error("positive --n and nonnegative --places required")
    if args.K is not None and args.H is not None and args.q is None and args.X is None:
        result = KH(args.K, args.H, args.n, args.bits)
    elif (
        args.q is not None and args.X is not None and args.K is None and args.H is None
    ):
        result = qX(args.q, args.X, args.n, args.bits)
    else:
        ap.error("use --K ... --H ... or --q ... --X ...")
    for name, (a, b) in result.items():
        print(name, decimal(a, args.places, False), decimal(b, args.places, True))
