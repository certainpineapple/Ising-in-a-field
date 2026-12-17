"""Rational certificate for loop pressure and positive-field magnetization."""

from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import argparse
import json
from intervals import ln_bounds, decimal

TABLE = Path(__file__).resolve().parents[1] / "data" / "loop9.json"
from rod_field import Response, compose, transform, map_point


def physical(u, r, s):
    u, r, s = map(F, (u, r, s))

    def R(z):
        return (u + z) / (1 + u * z)

    def Y(z):
        return u * (1 - z) ** 2 / ((1 + u * z) * (u + z))

    return R(r) * R(s) / u, Y(r), Y(s)


def isotropic(a, v):
    a, v = F(a), F(v)
    if not 0 < a < v < 1 or v * v >= a:
        raise ValueError("need 0 < a < v < sqrt(a)")
    r = (v * v - a * a) / (1 - a * a * v * v)
    return a * a, r, r


def parameters(u, r, s):
    R = (u + r) / (1 + u * r)
    L = u / R
    top = (L - u) / (1 - u * L)
    if not 0 < s < top:
        raise ValueError("strict positive field required")
    S = (s + 7 * top) / 8
    L0 = (u + S) / (1 + u * S)
    A2 = u * (1 + L0) ** 2 / (1 - u * L0) ** 2
    # pi/(2d)<11/(7d), tan(t)<=t/(1-t^2/2).
    d = max(2, isqrt(int(A2 / S)) * 11 // 7)
    while True:
        t = F(11, 7 * d)
        if (t / (1 - t * t / 2)) ** 2 * A2 < S:
            break
        d += 1
    delta = min(u, 1 - u, 1 - r) / 4
    while True:
        k = 4 * delta / (1 - u - 2 * delta)
        jump = 2 * k + k * k
        if (R + jump) * (L0 + jump) < u - 2 * delta:
            break
        delta /= 2
    C = ln_bounds(5 + 4 * A2 / S, 40)[1]
    return S, d, delta, C


def coeffs(table, n, r, w):
    out = [0 * r, 0 * r]
    for b in range(2, n + 1):
        row = table[b - 2]
        if row["b"] != b:
            raise ValueError("table order")
        num = sum(v * r**i * w**j for i, j, v in row["N"])
        den = sum(v * r**i for i, v in enumerate(row["D"]))
        out.append(num / (b * den))
    return out


def evaluate(u, r, s, n=9, bits=120, path=TABLE):
    u, r, s = map(F, (u, r, s))
    table = json.loads(Path(path).read_text("ascii"))
    if not all(0 < v < 1 for v in (u, r, s)) or not 2 <= n <= table["n"]:
        raise ValueError("invalid parameters or order")
    X, Y, Z = physical(u, r, s)
    S, d, delta, C = parameters(u, r, s)
    dU = (1 + r) * (1 + s) / (1 - r - s - 3 * r * s)
    base = (1 - u) / (1 + u)

    def speed(z):
        return -2 * z * (1 - z) / (1 + z) * base * dU

    a, x, y = Response(u, -2 * u * dU), Response(r, speed(r)), Response(s, speed(s))
    w = (1 - a) ** 2 / a
    # Compose first with eta/(1+eta), then eta=sinh^2(atanh(sqrt(z))/d).
    series = coeffs(table["rows"], n, x, w)
    g = compose(series, [F(0)] + [S * (-1) ** (i - 1) for i in range(1, n + 1)])
    g = compose(g, transform(n, F(1, d)))
    star = map_point(y / S, d)
    val = sum(v * star**i for i, v in enumerate(g))
    z = star.a
    tail = z ** (n + 1) / (1 - z)
    slope = z**n * (n + 1 - n * z) / (1 - z) ** 2
    ep = 2 * C * tail
    em = 2 * C * (2 * dU / delta * tail + abs(star.b) * slope)
    lo, hi = ln_bounds(
        ((1 + u) / ((1 + u * r) * (1 + u * s))) ** 4 / (X**2 * Y * Z), bits
    )
    return {
        "X": X,
        "Y": Y,
        "Z": Z,
        "n": n,
        "beta": F(1, d),
        "sigma": S,
        "z": z,
        "delta": delta,
        "p": (lo / 4 + max(0, val.a - ep), hi / 4 + val.a + ep),
        "M": (max((1 - X) / (1 + X), base + val.b - em), min(1, base + val.b + em)),
        "ep": ep,
        "em": em,
        "correction": val.a,
        "response": val.b,
    }


def compare(a, v, n=9, report=True, path=TABLE):
    from positive_spectrum import Spectral

    a, v = F(a), F(v)
    result = evaluate(*isotropic(a, v), n=n, path=path)
    q = a * (1 - v * v) / (v * (1 - a * a))
    y = v * v / a
    if y * y != result["X"] or q * q != result["Y"] or q * q != result["Z"]:
        raise ArithmeticError("parameter conversion")
    ref = Spectral(q, n=16, b=F(1)).solve(y, bits=110)
    if report:
        print("q", q, "exp(-h)", y, "z", float(result["z"]), "beta", result["beta"])
    for k in ("p", "M"):
        left, right = result[k]
        if max(left, ref[k][0]) > min(right, ref[k][1]):
            raise ArithmeticError(k)
        if report:
            print(
                k,
                decimal(left, 19, False),
                decimal(right, 19, True),
                "widths",
                float(right - left),
                float(ref[k][1] - ref[k][0]),
            )
    return result, ref


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--urs", nargs=3, type=F)
    cli.add_argument("--n", type=int, default=9)
    cli.add_argument("--table", default=TABLE)
    arg = cli.parse_args()
    if arg.urs:
        ans = evaluate(*arg.urs, n=arg.n, path=arg.table)
        for k in ("X", "Y", "Z", "beta", "delta"):
            print(k, ans[k])
        print("z", float(ans["z"]))
        for k in ("p", "M"):
            l, h = ans[k]
            print(k, decimal(l, 22, False), decimal(h, 22, True), "width", float(h - l))
    else:
        for a, v in [(F(1, 16), F(9, 128)), (F(1, 8), F(5, 32)), (F(1, 5), F(17, 80))]:
            compare(a, v, arg.n, path=arg.table)
