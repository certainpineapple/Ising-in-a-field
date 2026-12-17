"""Positive majority weights conditioned on the zero-field pressure."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from intervals import ln_bounds
from inverse_zero import zero_field


@lru_cache(maxsize=16)
def ground_factor(q, bits):
    return zero_field(q * q, terms=16384, bits=bits)


def select_support(L, x, t, ratio, bits, limit=4096):
    """Rigorous intervals for C_k, C_k(x), Y_k and x^k at one support line.

    The choice of k affects tightness only. The integer iterates are dyadic
    lower/upper bounds. Each call uses O(limit) time and O(1) scalar storage.
    """
    S = 1 << (bits + 24)

    def dyad(a, b):
        return (a * S) // 1, -((-b * S) // 1)

    ca, cb = dyad(*ln_bounds(2, bits + 20))
    va, vb = dyad(*ln_bounds(2 / (1 + t), bits + 20))
    ya, yb = dyad(1 - t, 1 - t)
    xa, xb = dyad(x, x)
    ta, tb = dyad(t, t)
    goal = (ratio * S) // 1
    ba = bb = pa = pb = S
    for j in range(1, max(L, limit) + 1):
        ba, bb = ba * (2 * j - 1) // (2 * j), -((-bb * (2 * j - 1)) // (2 * j))
        pa, pb = pa * xa // S, -((-pb * xb) // S)
        if j >= L and (ca - bb // (2 * j) <= goal or j >= limit):
            return j, *(Q(z, S) for z in (ca, cb, va, vb, ya, yb, pa, pb, ba, bb))
        ca -= -((-bb) // (2 * j))
        cb -= ba // (2 * j)
        va -= -((-bb * pb) // (2 * j * S))
        vb -= ba * pa // (2 * j * S)
        ya -= -((-tb * bb * pb) // (S * S))
        yb -= ta * ba * pa // (S * S)
    raise ArithmeticError("support not found")


def improve(q, t, d, atom, rest, Lx, Y, magnetic, residual, bits):
    """Inputs at an exact rational corner, with a lower bound on M0.

    rest is sum_{1<=j<L} (1-d_j) a_j x^j, L=len(d).
    Lx brackets C_L(x). Y is Y_L. No stored Ising series is needed.
    """
    if not 0 < q < 1 or not 0 < t < 1:
        return magnetic, residual, None
    L = len(d)
    x = 1 - t * t
    D = d[-1] - atom
    if not D:
        return magnetic, residual, None
    j0, j1 = ground_factor(q, bits)
    jlo = ln_bounds(j0, bits + 8)[0]
    jhi = ln_bounds(j1, bits + 8)[1]
    a, b = ln_bounds(2, bits + 8)
    r = Q(0)
    for j in range(1, L):
        c = Q(comb(2 * j, j), 4**j * 2 * j)
        a -= c
        b -= c
        r += (1 - d[j]) * c
    if a <= 0:
        return magnetic, residual, None
    rlo = max(Q(0), jlo - r - (1 - d[-1]) * b)
    rhi = min(D * b, jhi - r - (1 - d[-1]) * a)
    if rhi < rlo:
        raise ArithmeticError("zero-field mass")
    k, cl, ch, vl, vh, yl, yh, pl, ph, bl, bh = select_support(L, x, t, rlo / D, bits)
    pl = max(Q(0), pl)
    cl = max(Q(0), cl)
    # Pressure. Lower support has slope x^k, upper chord connects L and infinity.
    u, v = residual
    lo = rest + (1 - d[-1]) * Lx[0] + pl * rlo + D * min(Q(0), vl - ph * ch)
    hi = rest + (1 - d[-1]) * Lx[1] + rhi * Lx[1] / a
    residual = max(u, lo), min(v, hi)
    # M = upper_m - sum_{m>=L} pi_m Y_m.
    lo, upper_m = magnetic
    hi = upper_m
    sl, sh = 2 * k * t * pl, 2 * k * t * ph
    if (L + 1) * t * t >= 1:
        # The slopes 2j t x^j decrease from j=L on.
        lo = max(lo, upper_m - rhi * Y / a)
        hi = min(hi, upper_m - sl * rlo - D * min(Q(0), yl - sh * ch))
    else:
        if k * t * t <= 1:
            lo = max(lo, upper_m - sh * rhi - D * max(Q(0), yh - sl * cl))
        if b > t and rlo > D * t:
            hi = min(hi, upper_m - Y * (rlo - D * t) / (b - t))
    if lo > hi or residual[0] > residual[1]:
        raise ArithmeticError("tail hull")
    # In the strong-field range the susceptibility kernel is convex as well.
    tail_chi = None
    if 2 * (L + 1) * t * t >= 5:
        slope = 2 * k * ((2 * k + 1) * t * t - 1)
        rL = 2 * L * Q(comb(2 * L, L), 4**L) * x**L
        below = slope * pl * rlo + D * min(Q(0), 2 * k * bl * pl - slope * ph * ch)
        above = rhi * rL / a
        tail_chi = max(Q(0), below), above, rL
        if below > above:
            raise ArithmeticError("susceptibility hull")
    return (lo, hi), residual, tail_chi
