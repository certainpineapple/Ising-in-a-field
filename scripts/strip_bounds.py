"""Certified strip brackets, using integer Collatz-Wielandt inequalities.

Parameters are the exact rational activities q = exp(-2K), z = exp(-2|H|).
The proof and definitions of the two boundaries are in paper/sections/strip_gap.tex.
Only the Python standard library is needed.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F


def column(n: int, q: F, z: F, front: int):
    """Return an integer multiple of D times B as an implicit matrix."""
    if n < 1 or front not in (0, 1) or not (0 < q < 1 and 0 < z <= 1):
        raise ValueError("need n >= 1, front in {0,1}, 0 < q < 1, 0 < z <= 1")
    a, b = q.numerator, q.denominator
    c, d = z.numerator, z.denominator
    size = 1 << n
    field = [c**j * d ** (n - j) for j in range(n + 1)]
    bonds = [a**j * b ** (n + 1 - j) for j in range(n + 2)]
    diagonal = []
    for i in range(size):
        broken = ((i ^ (i >> 1)) & ((size >> 1) - 1)).bit_count()
        broken += front * (i & 1) + (i >> (n - 1))
        diagonal.append(field[i.bit_count()] * bonds[broken])
    scale = d**n * b ** (2 * n + 1)

    def matvec(x):
        y = x[:]
        for j in range(n):
            step = 1 << j
            for base in range(0, size, 2 * step):
                for i in range(base, base + step):
                    v, w = y[i], y[i + step]
                    y[i], y[i + step] = b * v + a * w, a * v + b * w
        return [v * w for v, w in zip(diagonal, y)]

    return matvec, scale, diagonal


def perron(n: int, q: F, z: F, front: int, bits=68, steps=500):
    # Round the trial vector only. Each quotient is computed exactly.
    matvec, scale, x = column(n, q, z, front)
    # B[i,j] is between q**n and 1. Include that dynamic range in addition
    # to the diagonal so that very cold columns do not round to 1 too early.
    keep = (
        bits
        + 40
        + max(x).bit_length()
        - min(x).bit_length()
        + n * (q.denominator // q.numerator).bit_length()
    )
    lo, hi = F(0), None
    for _ in range(steps):
        y = matvec(x)
        a = b = 0
        for i in range(1, len(x)):
            if y[i] * x[a] < y[a] * x[i]:
                a = i
            if y[i] * x[b] > y[b] * x[i]:
                b = i
        lo = max(lo, F(y[a], x[a] * scale))
        top = F(y[b], x[b] * scale)
        hi = top if hi is None else min(hi, top)
        if (hi - lo) * (1 << bits) <= lo:
            return lo, hi
        shift = max(0, max(y).bit_length() - keep)
        x = [max(1, k >> shift) for k in y]
    raise ArithmeticError(
        f"Perron interval still wide at n={n}, front={front}. Increase steps."
    )


def bounds(n: int, q: F, z: F, bits=68, steps=500, cache=None):
    """Lower/upper bounds for exp(2p). Each returned pair encloses a strip estimate."""
    if n < 2:
        raise ValueError("need n >= 2")
    if cache is None:
        cache = {}

    def rho(r, front):
        key = r, q, z, front, bits, steps
        if key not in cache:
            cache[key] = perron(*key)
        return cache[key]

    def difference(front):
        a, b = rho(n, front)
        c, d = rho(n - 1, front)
        return (a / d) ** 2 / (q * q * z), (b / c) ** 2 / (q * q * z)

    return difference(1), difference(0)


def half_log(x: F, up: bool, digits=17):
    # ln in decimal is correctly rounded to nearest. Move one ulp outwards.
    if x == 1:
        return Decimal(0)
    with localcontext() as ctx:
        lost = max(
            0,
            x.denominator.bit_length() - abs(x.numerator - x.denominator).bit_length(),
        )
        ctx.prec = digits + 12 + lost // 3
        ctx.rounding = ROUND_CEILING if up else ROUND_FLOOR
        w = (Decimal(x.numerator) / Decimal(x.denominator)).ln()
        w = w.next_plus() if up else w.next_minus()
        ctx.prec = digits
        return w / Decimal(2)


def decimal_end(x: F, up: bool, digits=17):
    with localcontext() as ctx:
        ctx.prec = digits
        ctx.rounding = ROUND_CEILING if up else ROUND_FLOOR
        return Decimal(x.numerator) / Decimal(x.denominator)


def magnetization(
    n: int, q: F, z: F, pairs=3, ratio=F(97, 96), bits=68, steps=500, cache=None
):
    """Differentiate interpolated strip enclosures with a signed Lee-Yang remainder."""
    if pairs < 1 or ratio <= 1 or not 0 < z * ratio**pairs < 1:
        raise ValueError("need pairs >= 1, ratio > 1 and 0 < z * ratio**pairs < 1")
    if cache is None:
        cache = {}
    zz = [z] + [z * ratio**i for j in range(1, pairs + 1) for i in (-j, j)]
    xx = [(v + 1 / v) / 2 for v in zz]
    x = xx[0]
    product = F(1)
    weights = [F(0)]
    for j in range(1, len(xx)):
        a = xx[j]
        product *= x - a
        w = 1 / (a - x)
        for k in range(1, len(xx)):
            if k != j:
                w *= (x - xx[k]) / (a - xx[k])
        weights.append(w)
        weights[0] -= w
    lo = hi = F(0)
    for v, w in zip(zz, weights):
        (l, _), (_, u) = bounds(n, q, v, bits, steps, cache)
        pl = F(half_log(l, False, 15 + bits // 3))
        pu = F(half_log(u, True, 15 + bits // 3))
        lo += w * (pl if w >= 0 else pu)
        hi += w * (pu if w >= 0 else pl)
    order = len(xx)
    # P^(order) is positive since the interpolation degree is even.
    rem = product / (2 * order * (min(xx) - 1) ** order)
    lo += min(0, rem)
    hi += max(0, rem)
    return max((1 - z) / (1 + z), (1 / z - z) * lo), min(F(1), (1 / z - z) * hi)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(1, 2))
    p.add_argument("--z", type=F, default=F(1, 2))
    p.add_argument("--width", type=int, default=8)
    p.add_argument("--bits", type=int, default=68)
    p.add_argument("--steps", type=int, default=500)
    p.add_argument("--magnetization", action="store_true")
    p.add_argument("--pairs", type=int, default=3)
    p.add_argument("--ratio", type=F, default=F(97, 96))
    args = p.parse_args()
    if args.width < 2 or args.bits < 1 or args.steps < 1:
        p.error("need width >= 2, bits and steps >= 1")
    cache = {}
    print(f"q={args.q}, z={args.z}, pressures in natural logarithms")
    print("width    lower pressure       upper pressure       gap at most")
    for n in range(2, args.width + 1):
        (lower, _), (_, upper) = bounds(n, args.q, args.z, args.bits, args.steps, cache)
        assert lower <= upper
        print(
            f"{n:4d}     {half_log(lower, False):<20} {half_log(upper, True):<20} {half_log(upper / lower, True, 6)}"
        )
    if args.magnetization:
        l, u = magnetization(
            args.width,
            args.q,
            args.z,
            args.pairs,
            args.ratio,
            args.bits,
            args.steps,
            cache,
        )
        assert l <= u
        print(
            f"magnetization for H > 0 in [{decimal_end(l, False)}, {decimal_end(u, True)}]"
        )


if __name__ == "__main__":
    main()
