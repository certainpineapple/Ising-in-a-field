"""Exact pressure coefficients and elementary bounds for the Bessel scaling limit."""

from fractions import Fraction as F
from math import comb, factorial
from check_five_tori import plane_strip, series_traces
from check_five_rates import rotated_ratio
from check_projection import log_coeff
from projection_bounds import orbits
from intervals import row_transfer, decimal
from five_tori import weights


def square(width, q, order):
    """Reduced per-site series for the square torus. Only the axial transfer."""
    b = q.denominator
    n = width**2
    bits = n + (b ** (2 * n)).bit_length() + 1
    mask = (1 << (bits * (order + 1))) - 1
    step, _, den = row_transfer(width, q, F(1 << bits))
    result = 0
    for state, mult in orbits(width):
        v = [0] * (1 << width)
        v[state] = 1
        for _ in range(width):
            v = [x & mask for x in step(v)]
        result += v[state] * mult
    c = [
        F((result >> (bits * i)) & ((1 << bits) - 1), den**width)
        for i in range(order + 1)
    ]
    return tuple(x / n for x in log_coeff(c))


def coefficients(m, q, kmax=3, include_c=False):
    """[z^k] (p-J)/(2B) and optionally [z^k] (p-C)/B. No asymptotic inputs."""
    assert isinstance(q, F) and 0 < q < 1 and m >= 3 and kmax >= 0
    d = 3 * m - 1
    order = d + kmax
    s = q * q * (1 - q * q)
    u = 1 / (q * q) - 1
    plane = plane_strip(q, order)
    finite = series_traces(m, q, order)
    dual = square(2 * m, q, order) if include_c else None
    out = []
    for n, ref in enumerate(plane):
        p_j = ref - sum(w * finite[key][n] for key, w in weights.items())
        if include_c:
            p_c = ref - (2 * finite["D4"][n] + dual[n] - finite["D2"][n]) / 2
        if n < d:
            assert p_j == 0 and (not include_c or p_c == 0)
            continue
        scale = u * s**n * m ** (2 * (n - d))
        out.append((p_j / (2 * scale), p_c / scale if include_c else None))
    return out


def asymptotic(k, q):
    """Return (leading term, coefficient of 1/m) for F and G."""
    assert k >= 0
    u = 1 / (q * q) - 1
    a = F(1, factorial(k) ** 2)
    b = ((9 - 6 / u) * k * k + k) * a
    return (a - int(k == 0), b - (12 - 6 / u) * int(k == 1)), (a, b)


def ratio_coeff(series):
    """Formal division, valid for Q only below the first discarded order."""
    result = []
    for k, (a, b) in enumerate(series):
        if k == 0:
            assert b == 1
        assert b is not None
        result.append(a - sum(result[i] * series[k - i][1] for i in range(k)))
    return result


def bessel_bounds(z, terms=16):
    """Rational interval for sum z^k/(k!)^2 for nonnegative rational z."""
    assert isinstance(z, F) and 0 <= z < (terms + 1) ** 2
    assert isinstance(terms, int) and terms >= 1
    a = sum(z**k / factorial(k) ** 2 for k in range(terms))
    return a, a + z**terms / factorial(terms) ** 2 / (1 - z / (terms + 1) ** 2)


def direct(m, q, z):
    """Finite Q evaluated from traces, and enclosure of its limiting value."""
    x = z / (m * m * q * q * (1 - q * q))
    if not 0 < x < 1:
        raise ValueError("X must be strictly between 0 and 1")
    _, value = rotated_ratio(m, q, x)
    lo, hi = bessel_bounds(z)
    return value, (1 - 1 / lo, 1 - 1 / hi)


def primary_word_count(m, k):
    """Admissible leading pairs, allowing chords. At least one arm omits each end."""
    if k == 0:
        return 1
    with_both = comb(m + k - 2, k - 2) if k >= 2 else 0
    return comb(m + k, k) ** 2 - 2 * comb(m + k - 1, k - 1) ** 2 + with_both**2


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--width", type=int, nargs="+", default=[3, 4, 5, 6])
    parser.add_argument("--order", type=int, default=3)
    parser.add_argument("--q", type=F, default=F(1, 2))
    parser.add_argument("--dual", action="store_true")
    parser.add_argument("--z", type=F)
    args = parser.parse_args()
    for m in args.width:
        if args.z is not None:
            a, b = direct(m, args.q, args.z)
            print(
                m,
                "Q",
                decimal(a[0], 10, False),
                decimal(a[1], 10, True),
                "limit",
                decimal(b[0], 10, False),
                decimal(b[1], 10, True),
                flush=True,
            )
            continue
        series = coefficients(m, args.q, args.order, args.dual)
        for k, row in enumerate(series):
            for s, val, (l, b) in zip("FG", row, asymptotic(k, args.q)):
                if val is not None:
                    print(
                        m,
                        s,
                        k,
                        val,
                        "m^2 residual",
                        m * m * (val - l - b / m),
                        flush=True,
                    )
        if args.dual:
            print(
                m,
                "Q series through k=" + str(min(m, args.order)),
                ratio_coeff(series[: m + 1]),
                flush=True,
            )
