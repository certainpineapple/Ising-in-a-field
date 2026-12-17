"""Dyadic enclosures for the zero-field Onsager series."""

from fractions import Fraction as F


def zero_field(Y, terms=4096, bits=80):
    """Bounds for exp(p(K,0)-2K), where Y=exp(-4K).
    Use dyadic upper and lower iterates for the Onsager log series.
    """
    Y = F(Y)
    if not (0 < Y < 1 and terms >= 1 and bits > 0):
        raise ValueError("invalid zero-field parameters")
    v2 = 16 * Y * (1 - Y) ** 2 / (1 + Y) ** 4
    return log_integral_factor(1 + Y, v2, terms, bits)


def log_integral_factor(prefactor, v2, terms, bits):
    """prefactor * exp(-sum_j binom(2j,j)^2*(v2/16)^j/(4j))."""
    if not (0 <= v2 <= 1 and terms >= 1 and bits >= 1):
        raise ValueError("invalid log integral parameters")
    u, v = v2.numerator, v2.denominator
    scale0 = 1 << bits
    la = ha = scale0
    ls = hs = 0
    for k in range(1, terms + 1):
        top, bot = u * (2 * k - 1) ** 2, v * 4 * k * k
        la, ha = la * top // bot, -((-ha * top) // bot)
        ls += la // (4 * k)
        hs -= (-ha) // (4 * k)
        if ha < 2:
            break
    tail = F(1, 12 * k)
    if u < v:
        tail = min(tail, F(ha * u, scale0 * 4 * (k + 1) * (v - u)))
    l, h = F(ls, scale0), F(hs, scale0) + tail
    # Alternating Taylor bounds. Round once before taking powers.
    i, j = F((l * scale0) // 1, scale0), -F((-h * scale0) // 1, scale0)
    if not 0 <= i <= j < 1:
        raise ArithmeticError("increase zero-field precision")
    a = b = ta = tb = F(1)
    for k in range(1, 2 * (bits // 6 + 2)):
        ta, tb = -ta * j / k, -tb * i / k
        a += ta
        if k < 2 * (bits // 6 + 2) - 1:
            b += tb
    return F((prefactor * a * scale0) // 1, scale0), -F(
        (-prefactor * b * scale0) // 1, scale0
    )
