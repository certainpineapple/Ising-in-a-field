"""Exact activity series for a helical cylinder of the nearest-neighbor Ising model.
Use rational Y=exp(-4K). The field variable X=exp(-2H) is formal.
"""

from fractions import Fraction as F
from math import comb
from argparse import ArgumentParser


from box_strips import strip


def leading(m, Y):
    if m < 2:
        raise ValueError("m>=2")
    a = Y * (1 - Y)
    b = Y * (1 - Y) ** 2

    def t(j):
        return F((2 * j + 1) * comb(2 * j, j), 4**j)

    return a * (t(m - 1) * a ** (2 * m - 2) - b * t(m - 2) * a ** (2 * m - 4))


def data(m, Y):
    """Compute every coefficient of [z^m w^0] D through X^(2m-1).
    A row is (harmonic s, X-degree, coefficient of C)."""
    if type(m) is not int or m < 2:
        raise ValueError("m>=2")
    D = 2 * m - 1
    plane = strip(m, m, Y, D)
    A = [[] for j in range(m + 1)]
    for l in range(1, m + 1):
        for s in range((m - 1) // 2 + 1):
            P = strip(max(l, s), min(l, s), Y, m + l - 1)
            for i in range(1, len(P)):
                a = P[i] - plane[i]
                if a:
                    assert i >= l + s, (l, s, i, a)
                    A[l].append((s, i, a))
                    if s:
                        A[l].append((-s, i, a))
    U = [{(0, 0): F(1)}]
    for j in range(1, m + 1):
        out = {}
        for l in range(1, j + 1):
            for s, i, a in A[l]:
                for (t, d), c in U[j - l].items():
                    if d + i + (m - j) + abs(s + t) > D:
                        continue
                    key = (s + t, i + d)
                    out[key] = out.get(key, 0) - l * a * c / j
        U.append({key: a for key, a in out.items() if a})
    return tuple(U[m].get((0, i), F(0)) for i in range(D + 1))


def check(m, Y):
    a = data(m, Y)
    assert not any(a[:-1]), [(k, x) for k, x in enumerate(a[:-1]) if x]
    assert a[-1] == -leading(m, Y), (m, Y, a[-1], -leading(m, Y))
    return -a[-1]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("Y", type=F)
    a = p.parse_args()
    print("m, Y, [X^(2m-1)](J_m-p) =", a.m, a.Y, check(a.m, a.Y))
