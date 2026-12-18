"""Ising expansion in active labels between staggered 4 by 2 blocks.

Each bond carries one shared binary label. A crossing pair between two
blocks carries two labels. Inputs K,H are dimensionless and H is positive.
The default floating arithmetic is for checks, not interval certification.
"""

from math import asinh, atanh, cosh, exp, log, log1p, sinh, sqrt, tanh
from functools import lru_cache
from itertools import combinations


def beta(q, h, k):
    return asinh(
        sqrt(sinh(h + k) ** 2 + q * q / (1 - q * q) * sinh(2 * h) * sinh(2 * k))
    )


def endpoint(q, h, k):
    """Return the two unequal decoration legs, first endpoint h."""
    if h < 0 or k < 0 or not 0 < q < 1:
        raise ValueError("nonnegative fields and 0 < q < 1 required")
    if h + k == 0:
        edge = tanh(atanh(q) / 2)
        return edge, edge
    s = atanh(q * cosh(h - k) / cosh(h + k))
    d = atanh(q * sinh(k - h) / sinh(h + k))
    return tanh((s + d) / 2), tanh((s - d) / 2)


def parameters(K, H):
    if min(K, H) <= 0:
        raise ValueError("Use positive K,H and spin reversal for H<0")
    q = exp(-2 * K)
    lo, hi = H / 2, 2 * H / 3
    for _ in range(60):
        mid = (lo + hi) / 2
        if beta(q, mid, mid) < beta(q, H - mid, H):
            lo = mid
        else:
            hi = mid
    x = (lo + hi) / 2
    c, _ = endpoint(q, x, x)
    d, e = endpoint(q, H - x, H)
    u = exp(-2 * beta(q, x, x))
    return q, x, c, d, e, u


# Bits 0..7 correspond to the vertices of two rows of four sites, bottom first.
# External ports 0..11 are west (bottom first), east, south, north (left first).
PORT_SITES = (0, 4, 3, 7, 0, 1, 2, 3, 4, 5, 6, 7)
INTERNAL = tuple((i, i + 1) for i in range(8) if i % 4 != 3) + tuple(
    (i, i + 4) for i in range(4)
)


def block(q, c, d, e):
    """Return W_0, base magnetization, and a cached map to W(S)/W_0 and
    its uniform physical field derivative. Also supports exact rational inputs.
    """
    one = 1 + 0 * q
    legs = (c,) * 4 + (d, e, e, d) * 2
    row = []
    for spins in range(256):
        broken = sum(((spins >> i) ^ (spins >> j)) & 1 for i, j in INTERNAL)
        ports = sum(((spins >> s) & 1) << j for j, s in enumerate(PORT_SITES))
        row.append((ports, q**broken, 8 - 2 * spins.bit_count()))
    # The number of occupied ports of each type is all the leg weights need.
    masks = tuple(
        sum(1 << j for j in indices)
        for indices in ((0, 1, 2, 3), (4, 7, 8, 11), (5, 6, 9, 10))
    )
    factors = [
        c ** ((i & masks[0]).bit_count())
        * d ** ((i & masks[1]).bit_count())
        * e ** ((i & masks[2]).bit_count())
        for i in range(1 << len(legs))
    ]

    def raw(active):
        z, m = 0 * one, 0 * one
        for ports, weight, total in row:
            term = weight * factors[active ^ ports]
            z += term
            m += total * term
        return z, m

    w0, t0 = raw(0)

    @lru_cache(None)
    def norm(active):
        if not active:
            return one, 0 * one
        z, m = raw(active)
        return z / w0, (m - z * (t0 / w0)) / w0

    return w0, t0 / w0 / 8, norm


def bonds(w, h):
    """Internal shared labels in a rectangle of blocks with origins (4i+2j,2j).
    Each tuple is (bottom/left id, local bit, top/right id, local bit).
    """
    edges = []
    for y in range(h):
        for x in range(w):
            i = x + w * y
            for k in (0, 1):
                if x + 1 < w:
                    edges.append((i, 2 + k, i + 1, k))
                if y + 1 < h:
                    edges.append((i, 10 + k, i + w, 4 + k))
                    if x:
                        edges.append((i, 8 + k, i + w - 1, 6 + k))
    return edges


def mul(a, b):
    return a[0] * b[0], a[0] * b[1] + a[1] * b[0]


def brute_rectangle(w, h, n, norm):
    """Small independent reference by active edge subsets."""
    edges = bonds(w, h)
    out = [norm(0)]
    for k in range(1, n + 1):
        total, m = 0, 0
        for sub in combinations(edges, k):
            masks = {}
            for i, p, j, t in sub:
                masks[i] = masks.get(i, 0) | (1 << p)
                masks[j] = masks.get(j, 0) | (1 << t)
            z, dz = norm(0)
            for mask in masks.values():
                z, dz = mul((z, dz), norm(mask))
            total += z
            m += dz
        out.append((total, m))
    return out


def log_coeff(values):
    """Multivariate dual pairs, constant term (1,0)."""
    zero = 0 * values[0][0]
    out = [(zero, zero)]
    for k, (p, m) in enumerate(values[1:], 1):
        p, m = k * p + zero, k * m + zero
        for j in range(1, k):
            a, b = mul(out[j], values[k - j])
            p, m = p - j * a, m - j * b
        out.append((p / k, m / k))
    return out


def density(n, norm, rectangle):
    """Thermodynamic coefficients by the mixed first difference of rectangles."""
    out = [(0, 0)] * (n + 1)
    for w, h, sign in ((n + 1, n + 1, 1), (n + 1, n, -1), (n, n + 1, -1), (n, n, 1)):
        f = log_coeff(rectangle(w, h, n, norm))
        out = [(a + sign * x, b + sign * y) for (a, b), (x, y) in zip(out, f)]
    return [(p / 8, m / 8) for p, m in out]


def evaluate(K, H, n, rectangle=None):
    if rectangle is None:
        from sparse_brick import rectangle
    q, x, c, d, e, u = parameters(K, abs(H))
    base, M0, norm = block(q, c, d, e)
    P0 = 2 * K + abs(H) + log(base) / 8 - log1p(c * c * u) / 4 - log1p(d * e * u) / 2
    coeff = density(n, norm, rectangle)
    p = P0 + sum(a * u**k for k, (a, _) in enumerate(coeff))
    m = M0 + sum(b * u**k for k, (_, b) in enumerate(coeff))
    tail = u ** (n + 1) / (1 - u)
    return p, m if H > 0 else -m, 0.75 * tail / (n + 1), 2 * M0 * tail
