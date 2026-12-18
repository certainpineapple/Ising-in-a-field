"""Rational evaluation of the partial sum S_N of the circumference series (N>=1).
Positive field. Only finite rectangle traces are required. No spectral input.
"""

from fractions import Fraction as F
from argparse import ArgumentParser
from math import factorial
from filter_bounds import coefficients, weighted, validate
from intervals import decimal, ln_bounds


def weights(N, w):
    """S_N as an explicit linear combination of the first N+1 cylinder values."""
    if type(N) is not int or N < 1 or not isinstance(w, F) or not 0 < w < 1:
        raise ValueError("require N>=1, rational 0<w<1")
    r = 4 * w / (1 + w) ** 2
    c = coefficients(N, r)
    a = coefficients(N - 1, r) + [F(0)]
    cs = [2 * w**N * (x - w * y) / (1 - w * w) for x, y in zip(c, a)]
    assert sum(cs) == 1
    return r, cs


def bounds(N, q, X, diag=True, w=None, bits=140):
    """S encloses the infinite-length partial sum. tail bounds |S_N-Y|."""
    validate(3, q, X)
    if type(bits) is not int or bits < 20:
        raise ValueError("require at least 20 bits")
    nu = 2 if diag else 1
    R = X**nu
    if w is None:
        w = R / (4 - 3 * R)  # >= R/(1+sqrt(1-R))^2
    r, cs = weights(N, w)
    if r < R:
        raise ValueError("this implementation requires 4w/(1+w)^2 >= X^nu")
    n = (N + 3) ** 2
    L = 3
    while L <= N + 3 and 2 * n * R**L / (1 + R**L) > F(1, 4):
        L += 1
    k = L - 3
    W = sum(map(abs, cs))
    extra = max(0, W.numerator.bit_length() - W.denominator.bit_length() + 2)
    precision = bits + extra + 8

    def delta(l):
        z = R**l
        return 2 * z / (nu * l * (1 + z)), 4 * z / (1 + z) ** 2

    tp = tm = F(0)
    for l, c in enumerate(cs[:k], 3):
        dp, dm = delta(l)
        tp += abs(c) * dp
        tm += abs(c) * dm
    dp, dm = delta(n)
    if k <= N:
        v = 2 * n * R**L / (1 + R**L)
        u = v / (1 - v)
        amp = sum(map(abs, cs[k:])) + abs(sum(cs[k:]))
        U = 2 * w**N / (1 - w) * (2 * N * N / r) ** k / factorial(k)
        U = min(U, sum(abs(c) * r**j for j, c in enumerate(cs[k:])))
        tp += U * ln_bounds(1 / (1 - u), precision)[1] / (nu * n * L) + amp * dp
        tm += U * 2 * u / (1 - u) + amp * dm
    lo, hi, ma = weighted(cs, 3, n, q, X, diag, precision)
    sp = (lo - W * dp, hi + W * dp)
    sm = (ma - W * dm, ma + W * dm)
    return dict(
        N=N,
        n=n,
        k=k,
        r=r,
        w=w,
        amp=W,
        Sp=sp,
        SM=sm,
        tailp=tp,
        tailM=tm,
        p=(sp[0] - tp, sp[1] + tp),
        M=(max(F(0), sm[0] - tm), min(F(1), sm[1] + tm)),
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("q", type=F)
    parser.add_argument("X", type=F)
    parser.add_argument("--w", type=F)
    parser.add_argument("--axis", action="store_true")
    parser.add_argument("--places", type=int, default=22)
    a = parser.parse_args()
    if a.places < 1:
        parser.error("require positive decimal places")
    try:
        out = bounds(a.N, a.q, a.X, not a.axis, a.w, 4 * a.places + 50)
    except ValueError as e:
        parser.error(str(e))
    print("N,n,k,w,r =", out["N"], out["n"], out["k"], out["w"], out["r"])
    for name in ("p", "M"):
        for item in ("S" + name, name):
            lo, hi = out[item]
            print(
                item,
                "in",
                "["
                + decimal(lo, a.places, False)
                + ", "
                + decimal(hi, a.places, True)
                + "]",
            )
        print("|S_N-" + name + "| <=", decimal(out["tail" + name], a.places, True))
