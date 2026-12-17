"""Physical low-temperature polynomials from the reconstructed rational functions."""

from math import comb
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import json


@lru_cache(None)
def table(path=None):
    data = json.loads(
        (
            Path(path)
            if path
            else Path(__file__).resolve().parents[1] / "data" / "axis8.json"
        ).read_text("utf8")
    )
    return {r["b"]: (r["N"], r["D"]) for r in data}


def scaled_columns(b, end, path=None):
    """Yield b*[Z^a]f_b(X,Z), in ascending powers of X, for 1<=a<=end."""
    N, D = table(path)[b]
    if sum(1 for i, j, v in D if j == 0) != 1 or [0, 0, 1] not in D:
        raise ArithmeticError("bad denominator")
    hist = [[0]]
    for a in range(1, end + 1):
        v = [0] * (a * b + 1)
        for i, j, t in N:
            if j == a:
                v[i] += t
        for i, j, t in D:
            if 0 < j < a:
                for k, x in enumerate(hist[a - j]):
                    if x:
                        v[i + k] -= t * x
        if any(v[: max(a, b)]) or v[-1] != b:
            raise ArithmeticError(("support", a, b))
        hist.append(v)
        yield v


def isotropic(path=None):
    """Row m holds the integer coefficients of X*dL_m/dX."""
    s = max(table(path))
    out = [[F(0)] * (m * m // 4 + 1) for m in range(2 * s + 2)]
    for b in range(1, s + 1):
        for a, poly in enumerate(scaled_columns(b, 2 * s + 1 - b, path), 1):
            if a < b:
                continue
            for i, x in enumerate(poly):
                out[a + b][i] += F(x * i * (2 if a != b else 1), b)
    if any(x.denominator != 1 for row in out for x in row):
        raise ArithmeticError("nonintegral logarithmic derivative")
    return [list(map(int, row)) for row in out]


def evaluate(X, Y, Z, n=8, bits=90, path=None):
    """Full first n directional coefficients, then the map from the directional remainder bound."""
    from rod_field import Response, disc_radius, map_point, transform, compose
    from intervals import ln_bounds

    X, Y, Z = F(X), F(Y), F(Z)
    data = table(path)
    if not all(0 < v < 1 for v in (X, Y, Z)) or not 1 <= n <= max(data):
        raise ValueError("invalid parameters or order")

    def poly(row):
        v = [F(0), F(0), F(0)]
        for i, j, c in row:
            z = c * X**i * Z**j
            v[0] += z
            v[1] += i * z
            v[2] += i * i * z
        return Response(*v)

    f = [Response(0)] + [
        poly(data[b][0]) / (b * poly(data[b][1])) for b in range(1, n + 1)
    ]
    c = [f[0]] + [
        sum((-1) ** (j - k) * comb(j - 1, k - 1) * f[k] for k in range(1, j + 1))
        for j in range(1, n + 1)
    ]
    d, R = disc_radius(X)
    z = map_point(Y, d)
    g = compose(c, transform(n, F(1, d)))
    val = sum(v * z**j for j, v in enumerate(g))
    u = X / R
    ep = u * z ** (n + 1) / (1 - z)
    em, ec = 2 * ep, 4 * ep / (1 - u)
    lo, hi = ln_bounds(X * X * Y * Z, bits)
    return dict(
        p=(-hi / 4 + max(0, val.a - ep), -lo / 4 + min(X, val.a + ep)),
        M=(max((1 - X) / (1 + X), 1 - 2 * val.b - em), min(1, 1 - 2 * val.b + em)),
        chi=(max(0, 4 * val.c - ec), min((1 + X) / (1 - X), 4 * val.c + ec)),
    )


def compare(rows):
    from pressure_inverse import series_table
    from rod_pressure import expanded

    ref = series_table()
    old = extra = edge = 0
    for m, row in enumerate(rows[2:], 2):
        for n in range((m + 1) // 2, len(row)):
            if n < len(ref):
                if row[n] != ref[n][m]:
                    raise ArithmeticError(("prior", m, n))
                old += 1
            else:
                extra += 1
            k = m * m // 4 - n
            if m >= 4 and 0 <= k <= m - 2:
                if row[n] != n * expanded(m, k):
                    raise ArithmeticError(("edge", m, n))
                edge += 1
    return old, extra, edge


if __name__ == "__main__":
    import argparse
    from intervals import decimal

    ap = argparse.ArgumentParser()
    ap.add_argument("--save")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--X", type=F, default=F(1, 16))
    ap.add_argument("--Y", type=F, default=F(1, 16))
    ap.add_argument("--Z", type=F)
    ap.add_argument("--n", type=int, default=8)
    a = ap.parse_args()
    data = isotropic()
    if a.save:
        Path(a.save).write_text(
            json.dumps(dict(quantity="X*dL_m/dX", rows=data), separators=(",", ":"))
            + "\n",
            encoding="utf8",
            newline="\n",
        )
    if a.check:
        print("compared, additional, edge", compare(data))
    result = evaluate(a.X, a.Y, a.Y if a.Z is None else a.Z, a.n)
    for k, (lo, hi) in result.items():
        print(k, decimal(lo, 17, False), decimal(hi, 17, True))
