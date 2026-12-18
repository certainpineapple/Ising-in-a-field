"""Rigorous finite bounds from the common diagonal half-step spectrum.

Input Y=exp(-4 K), X=exp(-2 |H|) are rational in (0,1).
The certificates use integer traces and rational arithmetic only.
The small generalized eigenproblem supplies a trial polynomial. A bad
trial can only worsen the bounds or cause an explicit refusal.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm, isqrt
from cylinder_intervals import geometry, rotate, rows
from intervals import ln_bounds, decimal
from filter_bounds import rectangle, upper_root


def valid(n, Y, X):
    if not (
        type(n) is int
        and n >= 3
        and isinstance(Y, F)
        and isinstance(X, F)
        and 0 < Y < 1
        and 0 < X < 1
    ):
        raise ValueError("require integer n>=3 and rational 0<Y,X<1")


@lru_cache(maxsize=1024)
def torus(n, a, b, Y, X):
    """Return reduced Z and Z*M with periods (n,-n),(a,b)."""
    valid(n, Y, X)
    if type(a) is not int or type(b) is not int or min(a, b) < 0:
        raise ValueError("nonnegative exponents required")
    if a < b:
        return torus(n, b, a, Y, X)
    if not a:
        return F(2**n), F(0)  # identity moment, not a graph
    if a == b and a >= 3:
        q = F(isqrt(Y.numerator), isqrt(Y.denominator))
        if q * q == Y:
            z, M = rectangle(a, n, q, X, True)
            return z, z * M
    g, L, S, c, d = geometry(a, b)
    h = n * (L + S)
    den = Y.denominator ** (2 * g) * X.denominator**g
    ew = [Y.numerator**k * Y.denominator ** (2 * g - k) for k in range(2 * g + 1)]
    fw = [X.numerator**k * X.denominator ** (g - k) for k in range(g + 1)]
    gates = [(i, j, ew[p] * fw[t]) for i, j, t, p in rows(a, b)]
    size = 1 << a
    mask = (1 << g) - 1

    def rot(word, t):
        return sum(rotate((word >> i) & mask, t, g) << i for i in range(0, a, g))

    seen = set()
    z = mag = 0
    for x in range(size):
        if x in seen:
            continue
        cycle = {rot(x, t) for t in range(g)}
        seen.update(cycle)
        dest = rot(x, n * (c + d))
        v = [0] * size
        v[x] = 1
        for _ in range(h):
            w = [0] * size
            for i, j, weight in gates:
                w[j] += weight * v[i]
            v = w
        term = len(cycle) * v[dest]
        z += term
        mag += term * (g - 2 * (x & mask).bit_count())
    norm = den**h
    return F(z, norm), F(mag, g * norm)


def build(n, m, Y, X, radial=False):
    """A, B, C, O are the Gram forms with insertions 1,r,r^2,spin."""
    valid(n, Y, X)
    if type(m) is not int or m < 3:
        raise ValueError("need maximum width m>=3")
    d, L = divmod(m - 2, 2)
    basis = [(i, j) for i in range(d + 1) for j in range(i + 1) if i == j or not radial]

    def entry(u, v, t, mark):
        i, j = u
        k, l = v
        r = L + t
        return (
            torus(n, r + i + k, r + j + l, Y, X)[mark]
            + torus(n, r + i + l, r + j + k, Y, X)[mark]
        ) / 2

    def form(t, mark):
        return [[entry(u, v, t, mark) for v in basis] for u in basis]

    return basis, form(0, 0), form(1, 0), form(2, 0), form(0, 1)


def primitive(x):
    """Clear all denominators and rescale by the integer content."""
    den = lcm(*(a.denominator for a in x))
    y = [a.numerator * (den // a.denominator) for a in x]
    g = gcd(*y)
    if not g:
        raise ArithmeticError("zero direction")
    return [a // g for a in y]


def active(A):
    """A maximal independent subset, using positive-semidefinite elimination."""
    B = [r[:] for r in A]
    out = []
    for k, row in enumerate(B):
        if row[k] < 0:
            raise ArithmeticError("Gram form has a negative pivot")
        if not row[k]:
            if any(row[k:]):
                raise ArithmeticError("nonzero row with zero pivot")
            continue
        out.append(k)
        for i in range(k + 1, len(B)):
            f = B[i][k] / row[k]
            for j in range(k + 1, len(B)):
                B[i][j] -= f * row[j]
    return out


def sub(A, idx):
    return [[A[i][j] for j in idx] for i in idx]


def matvec(A, v):
    return [sum(a * x for a, x in zip(row, v)) for row in A]


def form(A, v):
    return sum(a * x for a, x in zip(matvec(A, v), v))


def solve(A, y):
    """Exact linear solve. Use row-specific scaling before elimination."""
    n = len(A)
    b = [primitive(row + [x]) for row, x in zip(A, y)]
    for k in range(n):
        p = next((i for i in range(k, n) if b[i][k]), None)
        if p is None:
            raise ArithmeticError("singular shift")
        b[p], b[k] = b[k], b[p]
        t = b[k]
        for i in range(k + 1, n):
            row = b[i]
            if row[k]:
                b[i] = [0] * (k + 1) + primitive(
                    [t[k] * a - row[k] * c for a, c in zip(row[k + 1 :], t[k + 1 :])]
                )
    ans = [F(0)] * n
    for i in reversed(range(n)):
        row = b[i]
        ans[i] = F(
            row[-1] - sum(a * x for a, x in zip(row[i + 1 : n], ans[i + 1 :])), row[i]
        )
    return primitive(ans)


def trial(A, B, rounds):
    """Shifted inverse iteration at a fixed rational shift; retain rank safely."""
    if type(rounds) is not int or rounds < 0:
        raise ValueError("nonnegative iteration count required")
    # Include the highest radial monomial first when taking the quotient.
    order = list(reversed(range(len(A))))
    idx = [order[k] for k in active(sub(A, order))]
    if not idx or idx[0] != len(A) - 1:
        raise ArithmeticError("missing initial vector")
    G, T = sub(A, idx), sub(B, idx)
    v = [1] + [0] * (len(idx) - 1)
    shift = T[0][0] / G[0][0]
    H = [[t - shift * g for t, g in zip(b, a)] for a, b in zip(G, T)]
    for _ in range(rounds):
        try:
            w = solve(H, matvec(G, v))
        except ArithmeticError:
            break
        if form(T, w) * form(G, v) < form(T, v) * form(G, w):
            break
        v = w
    p = [0] * len(A)
    for i, x in zip(idx, v):
        p[i] = x
    return p, len(idx)


def enclose(n, m, Y, X, matrices, v, bits=128, negative=False):
    """Certify a polynomial v by its observed mean, variance and total trace."""
    if type(bits) is not int or bits < 24:
        raise ValueError("at least 24 bits required")
    basis, A, B, C, O = matrices
    if len(v) != len(basis) or not all(isinstance(x, (int, F)) for x in v):
        raise ValueError("one rational per basis element required")
    D = form(A, v)
    if D <= 0:
        raise ArithmeticError("zero spectral weight")
    R = form(B, v) / D
    if R <= 0:
        raise ArithmeticError("zero mean")
    var = form(C, v) / D - R * R
    if var < 0:
        raise ArithmeticError("negative variance")
    excess = torus(n, m, m, Y, X)[0] / R**m - 1
    if excess < 0:
        raise ArithmeticError("inconsistent raw trace")
    gamma = F(1)
    precision = max(40, m, X.denominator.bit_length() + 4)
    if excess < 1:
        gamma = min(gamma, upper_root(excess, m, precision) if excess else F(0))
    # An independent gap bound is available from the external field.
    if X ** (2 * m) * (1 + excess) < 1:
        gamma = min(gamma, upper_root(X ** (2 * m) * (1 + excess), m, precision))
    if gamma >= 1:
        raise ArithmeticError("no certified separation; increase m or reduce n")
    eps = var / (R * R * (1 - gamma))
    loss = eps / (1 - gamma)
    z = X ** (2 * n)
    ep = z / (n * (1 + z))
    em = 4 * z / (1 + z) ** 2
    ll, lh = ln_bounds(1 / (Y * X), bits + 6)
    pl = ll / 2 + ln_bounds(R, bits + 6)[0] / (2 * n) - ep
    ph = lh / 2 + ln_bounds(R * (1 + eps), bits + 6)[1] / (2 * n) + ep
    mu = form(O, v) / D
    ml, mh = max(F(0), mu - 2 * loss - em), min(F(1), mu + 2 * loss + em)
    if negative:
        ml, mh = -mh, -ml
    if not pl <= ph or not ml <= mh or not -1 <= mu <= 1:
        raise ArithmeticError("inconsistent enclosure")
    return dict(
        p=(pl, ph),
        M=(ml, mh),
        S=R,
        variance=var,
        gamma=gamma,
        radialError=eps,
        excitedWeight=loss,
        ep=ep,
        em=em,
        stripM=-mu if negative else mu,
    )


def certificate(m, n, Y, X, bits=128, rounds=1, radial=False, negative=False):
    forms = build(n, m, Y, X, radial)
    v, rank = trial(forms[1], forms[2], rounds)
    result = enclose(n, m, Y, X, forms, v, bits, negative)
    result.update(rank=rank, basis=forms[0], coeff=v, m=m, n=n)
    return result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int, help="maximum row width")
    p.add_argument("n", type=int, help="long diagonal period")
    p.add_argument("Y", type=F)
    p.add_argument("X", type=F)
    p.add_argument(
        "--rounds", type=int, default=1, help="trial iterations; proof uses m"
    )
    p.add_argument("--places", type=int, default=22)
    p.add_argument("--negative", action="store_true")
    p.add_argument("--radial", action="store_true", help="use only equal powers")
    a = p.parse_args()
    if a.places < 1:
        p.error("positive number of places required")
    try:
        out = certificate(
            a.m,
            a.n,
            a.Y,
            a.X,
            bits=max(4 * a.places + 32, a.m * a.m),
            rounds=a.rounds,
            radial=a.radial,
            negative=a.negative,
        )
    except (ValueError, ArithmeticError) as e:
        p.error(str(e))
    print("m n rank", a.m, a.n, out["rank"])
    print("excited mass <=", decimal(out["excitedWeight"], a.places, True))
    for k in ("p", "M"):
        l, h = out[k]
        print(
            k,
            "[" + decimal(l, a.places, False) + ", " + decimal(h, a.places, True) + "]",
        )
        print("width <=", decimal(h - l, a.places, True))


if __name__ == "__main__":
    main()
