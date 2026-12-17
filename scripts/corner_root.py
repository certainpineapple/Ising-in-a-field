"""Certified real pressure from the positive scalar equation.
Pass boundary ratios as exact rational Taylor coefficients. No substitution
of a known pressure in the equation is used by enclose().
"""

from fractions import Fraction as F
from intervals import ln_bounds, decimal


def down(z, bits):
    s = 1 << bits
    return F((z * s) // 1, s)


def up(z, bits):
    return -down(-z, bits)


def exp_minus_lower(z, bits):
    if z < 0:
        raise ValueError()
    n = 1
    while z / n > F(1, 2):
        n *= 2
    z /= n
    # Partial alternating series ending at an odd degree.
    k = 1
    v = -z
    s = 1 + v
    while abs(v) > F(1, 1 << bits):
        k += 1
        v = -v * z / k
        s += v
        k += 1
        v = -v * z / k
        s += v
    s = down(s, bits)
    while n > 1:
        s = down(s * s, bits)
        n //= 2
    return s


def coefficients(first, hs, bits, upper):
    # Nonnegative interval-cover polynomial evaluated via renewal subtraction.
    # Round only after the entire exact recurrence.
    rnd = up if upper else down
    u = [F(1), first]
    f = [F(0), first]
    ratio = first
    for j, h in enumerate(hs, 2):
        ratio *= 1 + h
        u.append(u[-1] * ratio)
        f.append(u[j] - sum(f[i] * u[j - i] for i in range(1, j)))
        if f[-1] < 0:
            raise ArithmeticError("negative cover weight")
    return list(map(lambda y: rnd(y, bits), f))


def evaluate(f, z):
    y = 0
    for v in reversed(f):
        y = y * z + v
    return y


def conditional(row, x, cap):
    from corner_values import schur

    p = [F(c) / cap for c in row[1:]]
    g = schur(p, [F(1)] + [F(0)] * (len(p) - 1))
    l, u = F(-1), F(1)
    for c in reversed(g):
        l = (c + x * l) / (1 + c * x * l)
        u = (c + x * u) / (1 + c * x * u)
    return 1 + x * cap * l, 1 + x * cap * u


def enclose(q, x, R, N=None, bits=104):
    q, x = F(q), F(x)
    N = len(R) if N is None else N
    if not 0 < q < 1 or not 0 < x < 1 or not 2 <= N <= len(R) or bits < 16:
        raise ValueError()
    Y = q * q
    # R_j=1/r_j=1+x*c_j. The coefficient bound on c_j is q or Y.
    rr = []
    for j, row in enumerate(R[:N]):
        cap = Y if j else q
        y = evaluate(row, x)
        err = cap * x ** len(row) / (1 - x)
        c, d = conditional(row, x, cap)
        l = max(F(1), down(max(y - err, c), bits))
        h = min(1 + cap * x, up(min(y + err, d), bits))
        if l > h:
            raise ArithmeticError("ratio interval")
        rr.append((l, h))
    lo = []
    hi = []
    for i in range(1, N):
        l, h = rr[i - 1]
        u, v = rr[i]
        cap = 2 * q * x**2 if i == 1 else 2 * Y * x ** (i + 3)
        lo.append(max(0, down(l / v - 1, bits)))
        hi.append(up(min(cap, h / u - 1), bits))
        if lo[-1] > hi[-1]:
            raise ArithmeticError("interval weight")
    fl = coefficients(down(F(1) / rr[0][1], bits), lo, bits, False)
    fh = coefficients(up(F(1) / rr[0][0], bits), hi, bits, True)
    alpha = exp_minus_lower(2 * q * x * x + 2 * Y * x**5 / (1 - x), bits)
    theta = 1 - (1 - x) * alpha

    def greater(z):
        # True if the lower polynomial already exceeds 1.
        return evaluate(fl, z) > 1

    def smaller(z):
        # True if even the upper polynomial with its omitted tail is below 1.
        val = evaluate(fh, z)
        return val < 1 - theta ** (N - 1) or (
            alpha > 0 and val + fh[-1] * z**N * theta / (1 - theta) < 1
        )

    cap = up(rr[0][1], bits)
    low, high = F(1), cap
    for i in range(bits):
        y = (low + high) / 2
        if smaller(y):
            low = y
        else:
            high = y
    lower = low
    low, high = F(1), cap
    for i in range(bits):
        y = (low + high) / 2
        if greater(y):
            high = y
        else:
            low = y
    if lower > high:
        raise ArithmeticError("empty root interval")

    def pressure(l, h):
        return (
            ln_bounds(l * l / (q * q * x), bits)[0] / 2,
            ln_bounds(h * h / (q * q * x), bits)[1] / 2,
        )

    # Separate direct ratio test from the consecutive conditional probabilities.
    j = N - 1
    pl = max(1, rr[j][0] / (1 + 2 * Y * x ** (j + 4)))
    pu = rr[j][1]
    a, b = pressure(lower, high)
    c, d = pressure(pl, pu)
    if max(a, c) > min(b, d):
        raise ArithmeticError("root and ratio disagree")
    return {
        "root": (lower, high),
        "p_root": (a, b),
        "p_ratio": (c, d),
        "p": (max(a, c), min(b, d)),
    }


if __name__ == "__main__":
    from argparse import ArgumentParser
    import json
    from pathlib import Path
    from corner_boundary import decode

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--x", type=F, default=F(1, 2))
    pa.add_argument(
        "--file",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data" / "corner_boundary23.json",
    )
    pa.add_argument("--num", type=int)
    pa.add_argument("--places", type=int, default=18)
    opts = pa.parse_args()
    q, R = decode(json.loads(opts.file.read_text(encoding="utf8")))
    for key, (l, h) in enclose(q, opts.x, R, opts.num).items():
        print(
            key,
            decimal(l, opts.places, False),
            decimal(h, opts.places, True),
            "width %.4g" % float(h - l),
        )
