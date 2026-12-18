"""Short-strip enclosure of the error in J_5. Python standard library only.

Prescribed low-weight rows with independently computed residual. The solve and trace
calculation use certified dyadic intervals, with an exact comparison in tests.
"""

from fractions import Fraction as F
from math import lcm
from argparse import ArgumentParser
from boundary_profiles import mul, trace
from tilted_profiles import TiltedStrips
from square_profiles import marked_interval
from intervals import decimal, ln_bounds
from five_tori import bounds


def integer_matrix(a):
    d = lcm(*(c.denominator for row in a for c in row))
    return [[c.numerator * (d // c.denominator) for c in row] for row in a], d


def scaled_solve(left, right):
    """Return U, b with left^-1 right = U/b, exact SPD pivots required."""
    a, ad = integer_matrix(left)
    c, cd = integer_matrix(right)
    n = len(a)
    rows = [r + t for r, t in zip(a, c)]
    prev = 1
    for j in range(n):
        row = rows[j]
        pivot = row[j]
        if pivot <= 0:
            raise ArithmeticError("dependent profiles")
        for i in range(j + 1, n):
            r = rows[i]
            mulj = r[j]
            for k in range(j + 1, 2 * n):
                r[k] = (pivot * r[k] - mulj * row[k]) // prev
        prev = pivot
    # The last pivot is det(a). The solution times det(a) is integral.
    d = prev
    u = [[0] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        r = rows[i]
        for j in range(n):
            y = d * r[n + j] - sum(r[k] * u[k][j] for k in range(i + 1, n))
            u[i][j] = y // r[i]
    # Recheck the full defining equation before using any result.
    if mul(a, u) != [[d * x for x in r] for r in c]:
        raise ArithmeticError("fraction-free solve failed")
    return [[ad * x for x in r] for r in u], d * cd


def dyadic_solve(left, right, length, precision):
    """Approximate left^-1 right. Verify the left inverse by integer multiplication."""
    a, ad = integer_matrix(left)
    c, cd = integer_matrix(right)
    k = len(a)
    bits = precision + 192
    for _ in range(5):
        b = 1 << bits
        tab = [
            [x * b // ad for x in row] + [b * int(i == j) for i in range(k)]
            for j, row in enumerate(a)
        ]
        for j in range(k):
            p = tab[j][j]
            if p <= 0:
                break
            r = [(x << bits) // p for x in tab[j]]
            tab[j] = r
            for i in range(k):
                if i != j:
                    factor = tab[i][j]
                    tab[i] = [x - ((factor * y) >> bits) for x, y in zip(tab[i], r)]
        else:
            v = [r[k:] for r in tab]
            av = mul(v, a)
            gap = max(
                sum(abs(x - b * ad * int(i == j)) for i, x in enumerate(row))
                for j, row in enumerate(av)
            )
            if gap < b * ad:
                u = [[x // cd for x in row] for row in mul(v, c)]
                norm = F(max(sum(map(abs, row)) for row in u), b)
                delta = F(gap, b * ad)
                eta = (F(k, b) + delta * norm) / (1 - delta)
                limit = max(F(1), norm + eta)
                if k * length * eta * limit ** (length - 1) <= F(1, 1 << precision):
                    return u, b, eta
        bits *= 2
    raise ArithmeticError("increase precision or check independence of the profiles")


def approx_trace(u, b, j, precision=150):
    """An enclosing rational interval for tr((U/b)^j), j>=1."""
    k = len(u)
    row_norm = max(sum(abs(t) for t in row) for row in u)
    exponent = ((row_norm + b - 1) // b + 1).bit_length()
    shift = precision + exponent * (j - 1) + (j * k * k).bit_length()
    m = [[int((x << shift) // b) for x in r] for r in u]

    def trpower(mat, j):
        # Trace can close the last product without forming its off-diagonal.
        if j == 1:
            return int(trace(mat))
        out = None
        while j > 0:
            if j % 2:
                if j == 1 and out is not None:
                    return sum(
                        x * y for r, c in zip(out, zip(*mat)) for x, y in zip(r, c)
                    )
                out = mul(out, mat) if out is not None else mat
            if j == 2 and out is None:
                return sum(x * y for r, c in zip(mat, zip(*mat)) for x, y in zip(r, c))
            if j > 1:
                mat = mul(mat, mat)
            j >>= 1
        return int(trace(out))

    z = F(trpower(m, j), 1 << (shift * j))
    delta = F(1, 1 << precision)
    return z - delta, z + delta


def profile_trace(n, s, q, X, rows, both=False, precision=154):
    box = TiltedStrips(n, q, X)
    zs = box.periodic(s)

    def kernel(l):
        return [[box.fixed(l, x, y) for y in rows] for x in rows]

    mid = kernel(2 * s)
    u, b, delta = dyadic_solve(kernel(s), mid, 1, precision)
    e = 1 - (trace(u) / b - len(u) * delta) / zs
    if not 0 <= e < 1:
        raise ArithmeticError("bad trace deficit")
    v, d, eta = dyadic_solve(mid, kernel(2 * s + 1), 2 * n if both else n, precision)
    out = {"residual": e, "calls": box.calls}
    for j in [n, 2 * n] if both else [n]:
        lo, hi = approx_trace(v, d, j, precision)
        lo -= F(1, 1 << precision)
        hi += F(1, 1 << precision)
        if not (n >= 2 * s and lo > 0 and zs >= 1):
            raise ArithmeticError("check width and precision")
        out[j] = lo, hi + j * zs ** ((j + s - 1) // s) * e**2
    return out


def delta_bounds(n=9, r=9, h=F(1, 2200), bits=145, q=F(1, 2), X=F(1, 12)):
    s = 2
    if n < 5 or not (r >= 1 and 0 < r * h < 1 and X * (1 + r * h) < 1):
        raise ValueError("invalid size or stencil")
    N = 2 * n * n
    rows = [0] + [1 << i for i in range(n)]
    rows.extend((1 << i) | (1 << j) for i in range(n) for j in range(i))
    model = profile_trace(n, s, q, X, rows, True, bits + 12)
    al, ah = model[n]
    x = 1 - model[2 * n][0] ** 2 / ah**4
    if not 0 <= x <= F(1, 8):
        raise ArithmeticError("four-sheet estimate not certified at this width")
    beta = (1 - 4 * x) / (1 - 2 * x)
    c0, c1 = ln_bounds(1 / (q * q * X), bits)
    plo = c0 / 2 + ln_bounds(al, bits)[0] / N + ln_bounds(beta, bits)[0] / (4 * N)
    phi = c1 / 2 + ln_bounds(ah, bits)[1] / N
    a = bounds(5, q, X, bits=bits)
    gap = (plo - a["J"][1], phi - a["J"][0])
    samples = {}
    worst = model["residual"]
    calls = model["calls"]
    for j in range(-r, r + 1):
        if not j:
            continue
        item = profile_trace(n, s, q, X * (1 + j * h), rows, False, bits + 12)
        samples[j] = item[n]
        worst = max(worst, item["residual"])
        calls += item["calls"]
    ml, mh = marked_interval(N, r, h, model[n], samples)
    maggap = (a["J_H"][0] - mh / beta, a["J_H"][1] - ml)
    return {
        "p": (plo, phi),
        "M": (ml, mh / beta),
        "p-J": gap,
        "J_H-M": maggap,
        "x_upper": x,
        "worst": worst,
        "calls": calls,
        "rows": len(rows),
    }


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--n", type=int, default=9)
    arg.add_argument("--r", type=int, default=9)
    arg.add_argument("--step", type=F, default=F(1, 2200))
    arg.add_argument("--places", type=int, default=32)
    args = arg.parse_args()
    out = delta_bounds(args.n, args.r, args.step, bits=4 * args.places + 17)
    for key in ("p", "M", "p-J", "J_H-M"):
        l, h = out[key]
        print(
            key,
            "in",
            "["
            + decimal(l, args.places, False)
            + ", "
            + decimal(h, args.places, True)
            + "]",
        )
    for key in ("x_upper", "worst"):
        print(key, "<=", decimal(out[key], args.places, True))
    print("profiles", out["rows"], "strip queries", out["calls"])
