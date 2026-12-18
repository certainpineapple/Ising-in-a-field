"""Reproducible rational inputs for the Lee-Yang measure test."""

import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from four_anchors import both
from strip_bounds import decimal_end
from temperature_bounds import exp_bounds
from weak_thermal import zero_pressure


def farey(x, N):
    """Adjacent rationals of denominator <= N enclosing x."""
    if x.denominator <= N:
        return x, x
    a, b, c, d = 0, 1, 1, 0
    u, v = x.numerator, x.denominator
    while True:
        m = u // v
        if b + m * d > N:
            break
        a, b, c, d = c, d, a + m * c, b + m * d
        u, v = v, u - m * v
    k = (N - b) // d
    return tuple(sorted((F(a + k * c, b + k * d), F(c, d))))


def nearby(Y, w, N, up):
    c = (2 * Y - 1) * w / (1 + w * w)
    h = 1 - 4 * c * c
    unit = 1 << 160
    q = F(isqrt((h.numerator * unit**2) // h.denominator), unit)
    p = (2 * c / (1 + q), 2 * c / (1 + q + F(1, unit)))
    return farey(sorted(p)[up], N)[up]


def rational_pairs(K, H, N):
    with localcontext() as ctx:
        ctx.prec = 60
        yl, yh = exp_bounds(-4 * Decimal(K), 60)
        wl, wh = exp_bounds(-Decimal(H), 60)
    wl, wh = farey(wl, N)[0], farey(wh, N)[1]
    return [(nearby(y, w, N, up), w) for up, (y, w) in enumerate(((yl, wl), (yh, wh)))]


def row(K, H, n, N, solver=both):
    pair = rational_pairs(K, H, N)
    high, low = [solver(b, w, n, bits=82, terms=180000, fixed=108) for b, w in pair]

    def output(a, b):
        if a > b:
            raise ArithmeticError("inconsistent endpoints")
        return [str(decimal_end(a, False, 21)), str(decimal_end(b, True, 21))]

    return dict(
        H=H, N=N, p=output(low[0][0], high[0][1]), m=output(low[1][0], high[1][1])
    )


def example():
    K, n = "0.44", 20
    a, b = zero_pressure(K, 2300000)
    out = dict(
        K=K,
        n=n,
        p0=[str(decimal_end(a, False, 22)), str(decimal_end(b, True, 22))],
        values=[],
    )
    for h in (
        ".08",
        ".10",
        ".115",
        ".12",
        ".13",
        ".145",
        ".16",
        ".18",
        ".20",
        ".22",
        ".25",
        ".28",
        ".32",
        ".37",
        ".44",
    ):
        N = 1 << (
            13
            if F(h) < F(".16")
            else 16
            if F(h) < F(".22")
            else 21
            if F(h) < F(".32")
            else 27
        )
        out["values"].append(row(K, h, n, N))
        print(out["values"][-1], flush=True)
    return out


if __name__ == "__main__":
    ref = (
        Path(__file__).resolve().parents[1]
        / "data"
        / "field_constraints"
        / "anchor_table.json"
    )
    if example() != json.loads(ref.read_text(encoding="utf-8")):
        raise ArithmeticError("the reconstructed data differ")
    print("Zero-field pressure and all 15 auxiliary rows agree.")
