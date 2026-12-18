"""Direct disk in the vertical edge parameter, with an even-in-c response bound."""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
from loop_field import physical, coeffs, isotropic, TABLE
from intervals import ln_bounds, decimal
from rod_field import Response


def upper(x, bits=96):
    """Upper square root, rounded outward."""
    scale = 1 << bits
    return F(isqrt(int(x * scale * scale)) + 1, scale)


def radius(R, w, eta=F(0), bits=96):
    """Fixed real w=c^2, optionally |c'-c|<=eta and |r'|<=R."""
    B = upper((1 + R) ** 2 + w * R**2, bits) + upper(R * (4 + w), bits)
    B += eta * (R + upper(R, bits))
    return ((1 - R) / B) ** 2


def even_radius(r, W):
    """For arbitrary complex |w'|<=W."""
    B = 1 + r + 2 * upper(r) + upper(W) * (r + upper(r))
    return ((1 - r) / B) ** 2


def derivative_bound(s, n, margin, S):
    if S <= s:
        return None
    t = s / S
    return t ** (n + 1) / ((n + 1) * (1 - t) * margin)


def evaluate(u, r, s, n=9, bits=120, path=TABLE):
    u, r, s = map(F, (u, r, s))
    table = json.loads(Path(path).read_text("ascii"))
    if not all(0 < v < 1 for v in (u, r, s)) or not 2 <= n <= table["n"]:
        raise ValueError("invalid parameters or order")
    X, Y, Z = physical(u, r, s)
    if X >= 1:
        raise ValueError("need positive field")
    w = (1 - u) ** 2 / u
    S = radius(r, w)
    if S <= s:
        raise ValueError("use the lens continuation")
    dU = (1 + r) * (1 + s) / (1 - r - s - 3 * r * s)
    base = (1 - u) / (1 + u)
    dr = -2 * r * (1 - r) / (1 + r) * base * dU
    ds = -2 * s * (1 - s) / (1 + s) * base * dU
    dw = 2 * (1 / u - u) * dU
    f = coeffs(table["rows"], n, Response(r, dr), Response(w, dw))
    val = sum(v * Response(s, ds) ** k for k, v in enumerate(f))
    t = s / S
    ep = t ** (n + 1) / ((n + 1) * (1 - t))
    er = ew = None
    for j in range(1, 150):
        h = F(1, 1 << j)
        a = derivative_bound(s, n, h * (1 - r), radius(r + h * (1 - r), w))
        if a is not None:
            er = min(er, a) if er is not None else a
        b = derivative_bound(s, n, h * (1 + w), even_radius(r, w + h * (1 + w)))
        c = derivative_bound(s, n, h * upper(1 + w), radius(r, w, h * upper(1 + w)))
        for speed, bound in [(dw, b), (dU * upper(4 + w), c)]:
            if bound is not None:
                ew = min(ew, speed * bound) if ew is not None else speed * bound
        if j >= 24 and er is not None and ew is not None:
            break
    if er is None or ew is None:
        raise ArithmeticError("use more precision for radii")
    em = abs(dr) * er + ew + abs(ds) * t ** (n + 1) / (s * (1 - t))
    lo, hi = ln_bounds(
        ((1 + u) / ((1 + u * r) * (1 + u * s))) ** 4 / (X**2 * Y * Z), bits
    )
    return {
        "X": X,
        "Y": Y,
        "Z": Z,
        "n": n,
        "ratio": t,
        "radius": S,
        "p": (lo / 4 + max(0, val.a - ep), hi / 4 + val.a + ep),
        "M": (max((1 - X) / (1 + X), base + val.b - em), min(1, base + val.b + em)),
        "ep": ep,
        "em": em,
        "correction": val.a,
        "response": val.b,
    }


if __name__ == "__main__":
    for a, v in [
        (F(1, 16), F(9, 128)),
        (F(1, 8), F(5, 32)),
        (F(1, 5), F(17, 80)),
        (F(9999, 10000), F(99991, 100000)),
    ]:
        result = evaluate(*isotropic(a, v))
        print("a,v", a, v, "ratio", float(result["ratio"]))
        for k in ("p", "M"):
            l, h = result[k]
            print(k, decimal(l, 24, False), decimal(h, 24, True), float(h - l))
