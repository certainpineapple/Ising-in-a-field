"""Rational bounds for the axial/diagonal inverse correlation length in positive field.
Lower bound from four-sheet trace data. Upper bound from plus-strip determinants.
Only the standard library and local finite trace code are used.
"""

from fractions import Fraction as F
from argparse import ArgumentParser
from intervals import ln_bounds, decimal
from five_tori import traces
from doubling_bounds import seeds, double_step, up


def initial_seed(data, diag):
    base = seeds(data)
    if not base:
        return None
    lower, u, w = base
    if not diag:
        return u
    g, d = (data[k][0] for k in ("D2", "D4"))
    lower2 = (2 * d * d + lower * lower - g**4) / 2
    return d * d / lower2 - 1 if lower2 > 0 else None


def rate_lower(m, data, diag, bits=100, rounds=5):
    """Any positive output is a valid lower bound. No limiting input required."""
    x = initial_seed(data, diag)
    if x is None:
        return F(0)
    z = F(1)
    if not diag and "R4" in data:
        z = data["R2"][0] ** 2 / data["R4"][0]
    n = m
    best = F(0)
    for i in range(rounds + 1):
        if 0 < x < F(1, 4):
            best = max(best, -ln_bounds(4 * x, bits)[1] / n)
        if i == rounds or x <= 0:
            break
        try:
            _, y = double_step(x, z if i == 0 else F(1))
        except ValueError:
            break
        # Bound denominator growth, retaining at least bits significant bits.
        x = up(y, bits + max(0, y.denominator.bit_length() - y.numerator.bit_length()))
        n *= 2
    return best


def plus_transfer(w, q, X, diag=False):
    """B=D^(-1/2) T D^(1/2) where T is the symmetric positive transfer.
    D, B and outer boundary h are scaled individually by positive constants.
    """
    if (
        not isinstance(w, int)
        or w < 3
        or w % 2 != 1
        or not isinstance(q, F)
        or not isinstance(X, F)
        or not (0 < q < 1 and 0 < X < 1)
    ):
        raise ValueError("use an odd strip width >=3 and rational 0<q,X<1")
    a, b = q.numerator, q.denominator
    p, f = X.numerator, X.denominator

    def pw(t, n):
        return a**t * b ** (n - t)

    N = 1 << w
    pop = [i.bit_count() for i in range(N)]
    planes = [[(s, s + 2**i) for s in range(N) if not s >> i & 1] for i in range(w)]
    field = [p**j * f ** (w - j) for j in pop]
    if not diag:
        D = [field[i] * pw((i ^ (i << 1)).bit_count(), w + 1) for i in range(N)]
        h = [pw(j, w) for j in pop]

        def step(v):
            z = [x * d for x, d in zip(v, D)]
            for plane in planes:
                for i, j in plane:
                    x, y = z[i], z[j]
                    z[i], z[j] = b * x + a * y, a * x + b * y
            return z

        return D, h, step
    end = [(i & 1) + (i >> (w - 1)) for i in range(N)]
    D = [field[i] * pw(2 * end[i], 4) for i in range(N)]
    h = [pw(2 * pop[i] - end[i], 2 * w - 2) for i in range(N)]
    Do = [p**j * f ** (w - 1 - j) for j in pop[: N // 2]]
    aa, ab, bb = a * a, a * b, b * b

    def step(v):
        z = [x * d for x, d in zip(v, D)]
        for k in range(w - 1):
            for i, j in planes[k]:
                x, y = z[i], z[j]
                if i >> (k + 1) & 1:
                    z[i], z[j] = ab * x + aa * y, ab * x + bb * y
                else:
                    z[i], z[j] = bb * x + ab * y, aa * x + ab * y
        z = [(x + y) * d for x, y, d in zip(z, z[N // 2 :], Do)]
        z = z + z
        for k in reversed(range(w - 1)):
            for i, j in planes[k]:
                x, y = z[i], z[j]
                if i >> (k + 1) & 1:
                    z[i], z[j] = ab * (x + y), aa * x + bb * y
                else:
                    z[i], z[j] = bb * x + aa * y, ab * (x + y)
        return z

    return D, h, step


def upper_data(w, q, X, diag=False, depth=8, buffer=6, power=14):
    if min(depth, buffer, power) < 0:
        raise ValueError("iteration counts must be nonnegative")
    D, h, step = plus_transfer(w, q, X, diag)

    def advance(v, k):
        for _ in range(k):
            v = step(v)
        return v

    test = advance(h, power)
    ratio = max(F(x, y) for x, y in zip(step(test), test))
    edge = advance(h, buffer)
    y = [
        [x if (i >> (w // 2)) & 1 == s else 0 for i, x in enumerate(edge)]
        for s in range(2)
    ]

    def matrix(vec):
        return [
            [sum(x * d * z for x, d, z in zip(row, D, col)) for col in vec] for row in y
        ]

    def det(A):
        assert A[0][1] == A[1][0]
        return A[0][0] * A[1][1] - A[0][1] ** 2

    vec = [advance(v, depth) for v in y]
    A = matrix(vec)
    C = matrix([step(v) for v in vec])
    W, Wnext = det(A), det(C)
    assert 0 < W and 0 < Wnext < ratio * ratio * W
    cov = F(4 * W, sum(map(sum, A)) ** 2)
    return ratio * ratio * W / Wnext, cov


def rate_upper(w, q, X, diag=False, bits=100, **kwargs):
    bound, cov = upper_data(w, q, X, diag, **kwargs)
    depth = kwargs.get("depth", 8)
    hi = ln_bounds(bound, bits)[1]
    if depth > 0:
        hi = min(hi, -ln_bounds(cov, bits)[0] / depth)
    return hi


def enclose(m, q, X, w=None, bits=100, rounds=5, **kwargs):
    if w is None:
        w = m if m % 2 else m + 1
    raw = traces(m, q, X)
    out = {}
    for k, diag in [("axis", False), ("diagonal", True)]:
        lo = rate_lower(m, raw, diag, bits, rounds)
        hi = rate_upper(w, q, X, diag, bits, **kwargs)
        assert lo <= hi
        out[k] = lo, hi
    return out


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("m", type=int)
    arg.add_argument("q", type=F)
    arg.add_argument("X", type=F)
    arg.add_argument("--width", type=int)
    arg.add_argument("--places", type=int, default=10)
    a = arg.parse_args()
    if a.places < 1:
        arg.error("positive precision needed")
    s = enclose(a.m, a.q, a.X, a.width, bits=4 * a.places + 48)
    for k, (l, h) in s.items():
        print(
            k,
            "in",
            "[" + decimal(l, a.places, False) + ", " + decimal(h, a.places, True) + "]",
        )
