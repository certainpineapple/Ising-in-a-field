"""Matching limit, star corrections and spectral tests from inverse polynomials."""

from fractions import Fraction as F
from math import comb
from functools import lru_cache
from hashlib import sha256
from pressure_inverse import load_table, evalpoly, series_table

# Digest of the square-lattice dimer density entries in arXiv:1206.0872 Table I.
table_I = "56a56cb5abaab9de827735096dcf511fb00dcc6a0ab04c01129c68ee596b08dd"


def power(a, h, k):
    if a[0] != 1:
        raise ValueError("unit constant")
    c = [1]
    for i in range(1, k + 1):
        z = sum(((h + 1) * j - i) * a[j] * c[i - j] for j in range(1, i + 1))
        if isinstance(z, int):
            if z % i:
                raise ArithmeticError("power division")
            c.append(z // i)
        else:
            c.append(z / i)
    return c


def moments(q, n=46, table=None):
    # Moment of cos(theta)^2 for the Lee-Yang angle H=i*theta.
    q = F(q)
    if not 0 < q < 1:
        raise ValueError("q")
    Y = q * q
    B = load_table() if table is None else table
    if n < 1 or n >= len(B):
        raise ValueError("order")
    v = 1 / Y - 1
    a = [1] + [evalpoly(row, v) for row in B[1 : n + 1]]
    c = Y * (1 - Y) / 4
    return [F(1)] + [c**k * power(a, 2 * k, k)[k] for k in range(1, n + 1)]


def check_trig(q, n=46):
    q = F(q)
    a = [F(0)] + [evalpoly(row, q * q) for row in series_table()[1 : n + 1]]
    return [
        (comb(2 * k, k) - 2 * sum(comb(2 * k, k - j) * a[j] for j in range(1, k + 1)))
        * F(1, 4**k)
        for k in range(n + 1)
    ]


def columns(table=None):
    B = load_table() if table is None else table
    a = [1] + [row[0] for row in B[1:]]
    b = [0] + [row[1] if len(row) > 1 else 0 for row in B[1:]]
    m = [1]
    star = [0]
    for n in range(1, len(a)):
        x = power(a, 2 * n, n)[n]
        z = power(a, 2 * n - 1, n)
        h = sum(b[j] * z[n - j] for j in range(1, n + 1))
        m.append(x)
        star.append(x - 4 * h)
    return m, star


def local_columns(order):
    if order < 2:
        raise ValueError("order must be at least two")

    # Return series in the tree of self-avoiding walks.
    @lru_cache(None)
    def walk(x, y, seen, k):
        if k == 0:
            return (1,)
        v = (x, y)
        nxt = seen | {v}
        branches = [
            walk(i, j, nxt, k - 1)
            for i, j in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
            if (i, j) not in nxt
        ]
        h = [sum(r[i] for r in branches) for i in range(k)]
        a = [1]
        for i in range(1, k + 1):
            a.append(sum(h[l] * a[i - 1 - l] for l in range(i)))
        return tuple(a)

    def prod(a, b):
        return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))]

    x = walk(0, 0, frozenset(), order)
    blocked = frozenset()
    z = [4] + [0] * (order - 2)
    for i, j in [(0, 0), (1, 0), (0, 1), (-1, 0)]:
        z = prod(z, walk(i, j, blocked, order - 2))
        blocked = blocked | {(i, j)}
    walk.cache_clear()
    return list(x), [0, 0] + z


def nonpositive_pivot(A):
    # Fraction-free Sylvester test of a symmetric integer matrix.
    z = 1
    for k in range(len(A)):
        h = A[k][k]
        if h <= 0:
            return k, h
        for i in range(k + 1, len(A)):
            for j in range(k + 1, len(A)):
                x = A[i][j] * h - A[i][k] * A[k][j]
                if x % z:
                    raise ArithmeticError("inexact determinant")
                A[i][j] = x // z
        z = h
    return None


def rayleigh(m, y):
    # Basis 1,x,... with weight x^offset and x the squared spectral value.
    num, den = y.numerator**2, y.denominator**2
    r = len(m) // 2
    offset = len(m) - 2 * r
    return nonpositive_pivot(
        [
            [num * m[i + j + offset] - den * m[i + j + offset + 1] for j in range(r)]
            for i in range(r)
        ]
    )


def check_data(m):
    if len(m) < 25 or any(a % 2 for a in m[1:25]):
        return False
    data = [(-1) ** (i - 1) * n // 2 for i, n in enumerate(m[1:25], 1)]
    return sha256(",".join(map(str, data)).encode("ascii")).hexdigest() == table_I


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--order", type=int, default=9)
    args = p.parse_args()
    if not __debug__ or not 2 <= args.order <= 46:
        p.error("use 2 to 46 without -O")
    m, z = columns()
    assert check_data(m)
    print("dimer density table matched 1..24")
    assert local_columns(args.order) == (m[: args.order + 1], z[: args.order + 1])
    print("walk and star through", args.order)
    for q in [F(1, 2), F(9, 10)]:
        assert moments(q) == check_trig(q)
        print("ordinary angle moments through 46 matched for", q)
    lo = F("3.3492264066863159")
    hi = F("3.3492264066863160")
    k, r = rayleigh(m, lo)
    assert r < 0 and rayleigh(m, hi) is None
    print(
        "matching lower bound",
        lo,
        "negative minor size",
        k + 1,
        "negative digits",
        len(str(-r)),
    )
    print("order 46", m[-1], z[-1])
