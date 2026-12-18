"""Exact three-point coefficients by open rectangles with three pinned-site masks.
Positive boundary. No cover or topological projection is used.
"""

from fractions import Fraction as F
from math import factorial


def rect(width, height, marked, q, order):
    """Sum over negative-site sets containing all marked sites, unnormalized."""
    a, b = q.numerator, q.denominator
    edges = 2 * width * height + width + height
    den = b**edges
    bits = width * height + den.bit_length() + 1
    mask = (1 << ((order + 1) * bits)) - 1
    size = 1 << width
    pairs = [
        [(s, s + (1 << i)) for s in range(size) if not (s >> i) & 1]
        for i in range(width)
    ]
    sites = [s.bit_count() for s in range(size)]
    side = [(s ^ (s << 1)).bit_count() for s in range(size)]
    factors = [a**n * b ** (width + 1 - n) for n in side]
    v = [1] + [0] * (size - 1)
    for y in range(height):
        row = sum(1 << x for x, yy in marked if yy == y)
        for part in pairs:
            for i, j in part:
                r, t = v[i], v[j]
                v[i], v[j] = b * r + a * t, a * r + b * t
        v = [
            ((t * factors[s]) << (bits * sites[s])) & mask if (s & row) == row else 0
            for s, t in enumerate(v)
        ]
    value = sum(t * a**n * b ** (width - n) for t, n in zip(v, sites))
    return [F((value >> (i * bits)) & ((1 << bits) - 1), den) for i in range(order + 1)]


def plane_series(m, h, q, kmax, pad=None):
    """T_h/(-8 a (sX)^(3m+h) m^h) in z=m^2*s*X for 0<=k<=kmax."""
    assert m >= 1 and h >= 0 and kmax >= 0 and 0 < q < 1 and isinstance(q, F)
    pad = kmax if pad is None else pad
    assert pad >= kmax
    size = m + h + 1 + 2 * pad, 2 * m + 1 + 2 * pad
    abc = [(pad, m + pad), (m + pad, 2 * m + pad), (m + h + pad, pad)]
    d = 3 * m + h + 1
    N = d + kmax

    def mult(x, y):
        return [sum((x[i] * y[k - i] for i in range(k + 1)), F()) for k in range(N + 1)]

    def div(x, y):
        assert y[0] == 1
        r = []
        for k in range(N + 1):
            r.append(x[k] - sum(r[i] * y[k - i] for i in range(k)))
        return r

    numerators = [
        rect(*size, [p for i, p in enumerate(abc) if mask >> i & 1], q, N)
        for mask in range(8)
    ]
    v = [div(x, numerators[0]) for x in numerators]
    pieces = [
        v[7],
        *(mult(v[i], v[7 - i]) for i in (1, 2, 4)),
        mult(v[1], mult(v[2], v[4])),
    ]
    w = [a - b - c - e + 2 * f for a, b, c, e, f in zip(*pieces)]
    assert all(x == 0 for x in w[:d])
    s = q * q * (1 - q * q)
    return [
        w[d + k] / (q**4 * s ** (d - 1 + k) * m ** (2 * k + h)) for k in range(kmax + 1)
    ]


def prediction(h, q, k):
    u = 1 / (q * q) - 1
    lead = F(1, factorial(k) * factorial(k + h))
    first = (k + F(h * (h + 1), 2) + (9 - 6 / u) * k * (k + h)) * lead
    return lead, first


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--width", nargs="+", type=int, default=[2, 3, 4, 5])
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--q", type=F, default=F(1, 2))
    parser.add_argument("--order", type=int, default=2)
    args = parser.parse_args()
    for m in args.width:
        vals = plane_series(m, args.offset, args.q, args.order)
        for k, v in enumerate(vals):
            c, b = prediction(args.offset, args.q, k)
            print(
                m,
                "h",
                args.offset,
                "k",
                k,
                v,
                "m^2 residual",
                m * m * (v - c - b / m),
                flush=True,
            )
