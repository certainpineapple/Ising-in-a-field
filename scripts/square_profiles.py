"""Square-accuracy trace bounds and certified bulk pressure and magnetization.

Local dependencies are included in the repository.
The reduced partition sum removes the same all-plus factor in every row.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, factorial, lcm, isqrt
from boundary_profiles import Selection, Strips, inverse, mul, trace
from tilted_profiles import TiltedStrips
from intervals import ln_bounds, decimal


def power_trace(a, j):
    """Trace of the j-th power of a rational matrix using a common denominator."""
    if j < 1:
        raise ValueError("positive power required")
    scale = lcm(*(c.denominator for r in a for c in r))
    b = [[c.numerator * (scale // c.denominator) for c in row] for row in a]
    b_power, i = None, j
    while i:
        if i & 1:
            b_power = mul(b_power, b) if b_power is not None else b
        i >>= 1
        if i:
            b = mul(b, b)
    return trace(b_power) / scale**j


def compressed(sel, both=True):
    """Power traces of the transfer restricted to span T^s[:,S]."""
    if not sel.rows or sel.box.n < 2 * sel.s:
        raise ValueError("need at least one row and n>=2s")
    n, s = sel.box.n, sel.s
    g = sel.kernel(2 * s)
    ritz = mul(inverse(g), sel.kernel(2 * s + 1))
    q2 = power_trace([[z / sel.zs for z in row] for row in mul(sel.inv, g)], 2)
    ratio = (sel.residual / q2) ** 2
    result = {"q2": q2, "ratio": ratio}
    for j in [n, 2 * n] if both else [n]:
        val = power_trace(ritz, j)
        upper = []
        if j * ratio < 1:
            upper.append(val / (1 - j * ratio))
        if j % s == 0:
            upper.append(val + j * sel.residual**2 * sel.zs ** (j // s))
        if not upper:
            # From lambda_0^s <= Z_s, using the next integer power as a safe bound.
            extra = max(F(1), sel.zs ** ((j + s - 1) // s))
            upper.append(val + j * sel.residual**2 * extra)
        result[j] = (val, min(upper))
    return result


def central_weights(r):
    if r < 1:
        raise ValueError("positive half-stencil size required")
    return [
        F((-1) ** (j + 1) * comb(2 * r, r + j), j * comb(2 * r, r))
        for j in range(1, r + 1)
    ]


def marked_interval(N, r, h, center, samples):
    """Derivative at z=1 of the positive-field Ising polynomial of degree <=N.
    Returns bounds on 1-2F'(1)/(N F(1)) in [0,1] by GKS. samples[j] encloses F(1+jh)."""
    if r * h >= 1 or h <= 0:
        raise ValueError("need 0<rh<1")
    a, b = center
    lo, hi = F(0), F(0)
    for j, c in enumerate(central_weights(r), 1):
        lp, hp = samples[j]
        lm, hm = samples[-j]
        l, u = c * (lp - hm), c * (hp - lm)
        lo += min(l, u)
        hi += max(l, u)
    tail = factorial(r) ** 2 * h ** (2 * r) * comb(N, 2 * r + 1) * (1 + r * h) ** N
    lo = max(F(0), lo / h - tail * b)
    hi = hi / h + tail * b
    return max(F(0), 1 - 2 * hi / (N * a)), min(F(1), 1 - 2 * lo / (N * b))


def experiment(
    n, s, t, q, X, cap, eps, r, h, bits=88, negative=False, tilted=False, seed=0
):
    if not (
        isinstance(h, F)
        and isinstance(eps, F)
        and n >= 2 * s
        and r >= 1
        and 0 < r * h < 1
        and X * (1 + r * h) < 1
        and 0 <= eps < 1
        and seed in (0, 1, 2)
        and (cap is None or cap >= 1)
    ):
        raise ValueError("require n>=2s, positive cap and r, 0<rh<1 and X(1+rh)<1")
    kind = TiltedStrips if tilted else Strips
    nu = kind.nu
    calls, maxw, worst, attained = 0, 0, F(0), True

    def node(j):
        nonlocal calls, maxw, worst, attained
        strip = kind(n, q, X * (1 + j * h))
        sel = Selection(strip, s, t)
        if seed:
            rows = [0] + [1 << i for i in range(n)]
            if seed == 2:
                rows.extend((1 << i) | (1 << ((i + 1) % n)) for i in range(n))
            if cap is not None and cap < len(rows):
                raise ValueError("cap is smaller than the prescribed list")
            sel.specified(rows)
            ok = sel.residual <= eps
        else:
            ok = sel.select(eps, cap)
        if cap is None and not seed and n % s:
            while 2 * n * sel.residual**2 >= sel.moments([2])[2][0] ** 2:
                sel.step()
        comp = compressed(sel, both=(j == 0))
        calls += strip.calls
        maxw = max(maxw, strip.max_width)
        worst = max(worst, sel.residual)
        attained = attained and ok
        return comp, sel

    center, sel = node(0)
    a, b = center[n]
    dc = center[2 * n][0]
    x = 1 - dc**2 / b**4
    N = nu * n * n
    samples = {j: node(j)[0][n] for j in range(-r, r + 1) if j}
    ml, mh = marked_interval(N, r, h, (a, b), samples)
    cl, ch = ln_bounds(1 / (q * q * X), bits)
    tl = cl / 2 + ln_bounds(a, bits)[0] / N
    th = ch / 2 + ln_bounds(b, bits)[1] / N
    lower = tl - 2 * X ** (nu * n) / (nu * n * (1 - X))
    mt = min(F(1), mh + 4 * X ** (nu * n) / (1 - X))
    if x <= F(1, 8):
        beta = (1 - 4 * x) / (1 - 2 * x)
        lower = max(lower, tl + ln_bounds(beta, bits)[0] / (4 * N))
        mt = min(mt, mh / beta)
    if not (0 <= x <= 1 and lower <= th and 0 <= ml <= mh <= mt <= 1):
        raise ArithmeticError("inconsistent enclosures")
    return {
        "p": (lower, th),
        "M": (-mt, -ml) if negative else (ml, mt),
        "x_bound": x,
        "central": center,
        "square_m": (ml, mh),
        "square": (tl, th),
        "rows": sel.rows,
        "residual": sel.residual,
        "worst": worst,
        "calls": calls,
        "max_width": maxw,
        "done": attained,
    }


def automatic(n, s, q, X, tilted=False, negative=False, threshold=None):
    """Complete n>=2s, s>=3 rule. An integer threshold relaxes the tolerance at an integer rate."""
    if threshold is not None and (not isinstance(threshold, int) or threshold < 1):
        raise ValueError("threshold must be a positive integer")
    if not (s >= 3 and n >= 2 * s):
        raise ValueError("require n>=2s and s>=3")
    kind = TiltedStrips if tilted else Strips
    small, large = kind(s, q, X), kind(2 * s, q, X)
    x = 1 - (large.periodic(s) / small.periodic(s) ** 2) ** 2
    if not 0 < x < 1:
        raise ArithmeticError("invalid purity defect")
    j = x.denominator.bit_length() - x.numerator.bit_length()
    if (x.numerator << j) < x.denominator:
        j += 1
    exp = (n * j + 2 * s - 1) // (2 * s)
    if threshold is not None:
        b = (2 * n - 1).bit_length()
        exp = max(1, threshold * j - (s + b - 1) // b)
    eps = F(1, 1 << exp)
    N = kind.nu * n * n
    h = min(F(1, 2 * N * n), (1 - X) / (2 * X * n))
    t = isqrt(s)
    out = experiment(n, s, t, q, X, None, eps, n, h, 2 * exp + 40, negative, tilted)
    out["short_x"] = x
    out["eps"] = eps
    out["calls"] += 2
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("s", type=int)
    parser.add_argument("t", type=int)
    parser.add_argument("q", type=F)
    parser.add_argument("X", type=F)
    parser.add_argument("--r", type=int, default=2)
    parser.add_argument("--step", type=F, default=F(1, 100000))
    parser.add_argument("--cap", type=int, default=10)
    parser.add_argument("--eps", type=F, default=F(1, 10**7))
    parser.add_argument("--places", type=int, default=17)
    parser.add_argument("--negative", action="store_true")
    parser.add_argument("--tilted", action="store_true")
    parser.add_argument(
        "--seed",
        type=int,
        choices=[0, 1, 2],
        default=0,
        help="0 selects by prefix. 1 uses empty and singleton rows only. "
        "2 also includes all neighboring pairs.",
    )
    a = parser.parse_args()
    if a.places < 1 or not 1 <= a.t < a.s:
        parser.error("require positive places and 1<=t<s")
    out = experiment(
        a.n,
        a.s,
        a.t,
        a.q,
        a.X,
        a.cap,
        a.eps,
        a.r,
        a.step,
        4 * a.places + 20,
        a.negative,
        a.tilted,
        a.seed,
    )
    print("central rows", out["rows"])
    print(
        "all targets attained",
        out["done"],
        "strip queries",
        out["calls"],
        "max free spins",
        out["max_width"],
    )
    for key in ("residual", "worst", "x_bound"):
        print(key, "<=", decimal(out[key], a.places, True))
    for key in ("p", "M"):
        l, h = out[key]
        print(
            key,
            "in",
            "[" + decimal(l, a.places, False) + ", " + decimal(h, a.places, True) + "]",
        )
        print("width <=", decimal(h - l, a.places, True))
