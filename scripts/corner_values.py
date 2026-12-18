"""Evaluate exact moment data using real Schur extremals.

Default: q=1/2 and X=1/2 from the saved 47-order calculation.
Use --k K to recompute the first 4*K-1 moments at a rational q.
Only recomputation needs numpy. Use --x NUM/DEN, --negative for H < 0.
"""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import gcd, comb, isqrt
import json
from intervals import ln_bounds, decimal


def verify(obj):
    """Consistency and uniqueness of the integer lift. Does not rerun the fields."""
    q = F(obj["q"])
    k = obj["k"]
    a = tuple(map(F, obj["coeff"]))
    if not (0 < q < 1 and k >= 1 and len(a) == 4 * k and a[0] == 0 and a[1] == q**4):
        raise ValueError("bad parameters or first moment")
    b = (q * q).denominator
    caps = [b ** (2 * j) for j in range(len(a))]
    if any(abs(c) > 1 or (c * d).denominator != 1 for c, d in zip(a, caps)):
        raise ValueError("coefficient bound or denominator failed")
    m = 1
    old = 0
    for entry in obj["fields"]:
        p = entry["prime"]
        if (
            type(p) is not int
            or not 4 * k < p <= 10000019
            or any(p % u == 0 for u in range(2, isqrt(p) + 1))
            or m % p == 0
            or not (q.numerator * q.denominator * (q.denominator**2 - q.numerator**2))
            % p
        ):
            raise ValueError("invalid field")
        z = entry["residues"]
        if any(
            len(entry[key]) != 2 * k
            or any(type(i) is not int or i < 1 for i in entry[key])
            for key in ["dimensions", "reach"]
        ):
            raise ValueError("malformed step data")
        if len(z) != len(a) or any(
            type(v) is not int
            or not 0 <= v < p
            or (c.numerator - c.denominator * v) % p
            for c, v in zip(a, z)
        ):
            raise ValueError("mismatched field")
        old = m
        m *= p
    if m == 1 or old <= 2 * caps[-1]:
        raise ValueError("insufficient primes for lift and one cross-check")
    return q, a


def saved(path=None):
    path = (
        Path(path)
        if path
        else Path(__file__).resolve().parents[1] / "data" / "corner_words47.json"
    )
    return verify(json.loads(path.read_text(encoding="utf8")))


def parameters(a):
    """Real Schur coefficients of (M-1)/(M+1), including zero."""
    if not a or a[0] != 0:
        raise ValueError("expected a[0]=0")
    p = [-F(x) for x in a]
    q = p.copy()
    q[0] = F(1)
    return schur(p, q)


def schur(p, q):
    """Parameters from two rational coefficient lists of the same length."""
    g = []
    while p:
        r = p[0] / q[0]
        g.append(r)
        if abs(r) > 1:
            raise ValueError("infeasible moments")
        if abs(r) == 1:
            if p != [r * y for y in q]:
                raise ValueError("inconsistent terminal data")
            break
        p, q = (
            [x - r * y for x, y in zip(p[1:], q[1:])],
            [y - r * x for x, y in zip(p[:-1], q[:-1])],
        )
        if p:
            f = q[0]
            p, q = [x / f for x in p], [x / f for x in q]
    return tuple(g)


@lru_cache(64)
def endpoints(a):
    """Return integer polynomials for M_min and M_max, low degrees first."""
    g = parameters(a)
    pairs = []
    for sign in (-1, 1):
        if abs(g[-1]) == 1:
            p, q = [int(g[-1])], [1]
            head = g[:-1]
        else:
            p, q = [sign], [1]
            head = g
        for r in reversed(head):
            v, w = r.numerator, r.denominator
            z, y = [0] + p, q + [0]
            p = [v * i + w * j for i, j in zip(y, z)]
            q = [w * i + v * j for i, j in zip(y, z)]
            d = gcd(*p, *q)
            if d > 1:
                p, q = [j // d for j in p], [j // d for j in q]
        pairs.append(
            (tuple(i + j for i, j in zip(q, p)), tuple(i - j for i, j in zip(q, p)))
        )
    return tuple(pairs)


def value(poly, x):
    s = F(0)
    for c in reversed(poly):
        s = s * x + c
    return s


def integral(pair, x, terms, bits=128):
    """Enclose integral_0^x (1-N(t)/D(t))/(2t) dt by dyadic residuals."""
    N, D = pair
    if not (0 < x < 1 and terms >= 1 and bits >= 1 and N[0] == D[0] > 0):
        raise ValueError()
    degree = len(D) - 1
    scale = 1 << (bits + comb(terms + degree, degree).bit_length())
    t = [scale]
    for j in range(1, terms + 1):
        z = N[j] * scale if j < len(N) else 0
        z -= sum(D[i] * t[j - i] for i in range(1, min(j, degree) + 1))
        t.append(z // D[0])
    y = F(0)
    for j in range(terms, 0, -1):
        y = x * (y - F(t[j], j))
    y /= 2 * scale
    err = x ** (terms + 1) / ((terms + 1) * (1 - x)) + F(terms, 2 * (1 << bits))
    return y - err, y + err


def bounds(q, x, a, negative=False, terms=0, bits=128):
    q, x, a = F(q), F(x), tuple(map(F, a))
    if not (
        0 < x < 1
        and 0 < q < 1
        and len(a) >= 2
        and a[0] == 0
        and a[1] == q**4
        and all(abs(v) <= 1 for v in a)
        and terms >= 0
        and bits >= 8
    ):
        raise ValueError("invalid parameters or moment data")
    n = len(a) - 1
    base1, base2 = ln_bounds(1 / (q * q * x), bits + 4)
    base1 /= 2
    base2 /= 2
    pressure = sum(c * x**j / j for j, c in enumerate(a[1:], 1))
    magnet = 1 - 2 * sum(c * x**j for j, c in enumerate(a))
    rem = x ** (n + 1) / (1 - x)
    pl, pu = max(0, pressure - rem / (n + 1)), pressure + rem / (n + 1)
    ml, mu = max(0, magnet - 2 * rem), min(1, magnet + 2 * rem)
    result = {"simple_p": (base1 + pl, base2 + pu), "simple_M": (ml, mu)}
    low, high = endpoints(a)
    ml = max(ml, value(low[0], x) / value(low[1], x))
    mu = min(mu, value(high[0], x) / value(high[1], x))
    if not terms:
        terms = 4 * (n + 1)
    pl = max(pl, integral(high, x, terms, bits)[0])
    pu = min(pu, integral(low, x, terms, bits)[1])
    if not (pl <= pu and ml <= mu):
        raise ArithmeticError("empty intersection")
    result.update(p=(base1 + pl, base2 + pu), M=(ml, mu))
    if negative:
        for name in ("M", "simple_M"):
            l, u = result[name]
            result[name] = (-u, -l)
    return result


if __name__ == "__main__":
    from argparse import ArgumentParser

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--q", type=F)
    pa.add_argument("--x", type=F, default=F(1, 2))
    pa.add_argument("--k", type=int)
    pa.add_argument("--file", type=Path)
    pa.add_argument("--terms", type=int, default=0)
    pa.add_argument("--places", type=int, default=22)
    pa.add_argument("--negative", action="store_true")
    args = pa.parse_args()
    if args.k is not None:
        if args.k < 1 or args.file:
            pa.error("choose --k >= 1 or --file")
        from corner_words import crt

        q = args.q if args.q is not None else F(1, 2)
        a, log = crt(q, args.k, False)
    else:
        q, a = saved(args.file)
        if args.q is not None and q != args.q:
            pa.error("use --k for another q")
    print("q", q, "X", args.x, "order", len(a) - 1)
    data = bounds(
        q, args.x, a, args.negative, args.terms, max(128, 4 * args.places + 24)
    )
    for name, (lo, hi) in data.items():
        print(
            name,
            decimal(lo, args.places, False),
            decimal(hi, args.places, True),
            "width %.4g" % float(hi - lo),
        )
