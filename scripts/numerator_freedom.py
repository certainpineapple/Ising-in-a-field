"""Dimensions and upper bounds for directional numerator differences."""

from math import gcd
from fractions import Fraction as F
from axis_recurrence import basis, cyclo


def left(b):
    slopes = sorted(
        F(i, j) for i, j, f, e in basis(b) for _ in range((e - 1) * j * (len(f) - 1))
    )
    sign = (-1) ** sum(e - 1 for i, j, f, e in basis(b) if f == (1, -1))
    L = [F(0)]
    for z in slopes:
        L.append(L[-1] + z)
    return int(L[-1]), len(slopes), sign, [-(-i // 1) for i in L]


def dim(b, u=0, v=0, n0=0, ext=False):
    """Exact dimension after support, leading poles, reflections and anchors."""
    c, d, sign, L = left(b)

    def lo(j):
        return max(L[j + v], n0 + 1, c - (b - 1) * (d - v - j - 1) if ext else 0)

    size = sum(
        max(0, c - u - lo(j) - lo(d - v - j) + 1) for j in range(b, d - v - b + 1)
    )
    return (size + (size % 2) * (-sign) * (-1) ** (u + v)) // 2


def vanish(b, u, v):
    E = [
        sum(e - 1 for i, j, f, e in basis(b) if cyclo(q // gcd(q, i)) == f)
        for q in range(1, b)
    ]
    return [
        max(0, e + min(v, 1 if q <= 2 else 2 * (q - 1)) - (2 * b + u) * (q == 1) - v)
        for q, e in enumerate(E, 1)
    ]


def bound(b, n0=0):
    """Upper bound using loop angular limits and all known top area coefficients."""
    u, v = 2, b + 1
    c, d, sign, L = left(b)
    V = vanish(b, u, v)
    count = 0
    for m in range(d - 2 * b - v + 1):
        low = max(L[b + v + m], n0 + 1, c - (b - 1) * (d - v - m - b - 1))
        width = c - u - 2 * low + 1
        degree = sum(max(0, a - m) * (len(cyclo(q)) - 1) for q, a in enumerate(V, 1))
        parity = -sign * (-1) ** (u + v + m + max(0, V[0] - m))
        h = max(0, width - degree)
        count += (h + h % 2 * parity) // 2
    # The layer bound need not improve the unfiltered dimension.
    return min(count, dim(b, u, v, n0, ext=True))


if __name__ == "__main__":
    print("b c d raw anchored area weak_axis angular_bound")
    for b in range(2, 13):
        print(
            b,
            *left(b)[:2],
            dim(b),
            dim(b, 2, 2),
            dim(b, 2, 2, ext=True),
            dim(b, 2, b + 1, ext=True),
            bound(b),
        )
