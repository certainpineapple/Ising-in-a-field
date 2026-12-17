"""Independent finite checks of the vertex tensor, edge comparison and matching polynomial."""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def box(l, w):
    edges = []
    for i in range(l * w):
        if i % w:
            edges.append((i - 1, i))
        if i >= w:
            edges.append((i - w, i))
    return l * w, edges


def tensor(n, edges, u):
    # weight by floor(d_i/2) and (-1)^(#odd/2)
    out = [F(0)] * (n + 1)
    for s in range(1 << len(edges)):
        d = [0] * n
        for j, (x, y) in enumerate(edges):
            if s >> j & 1:
                d[x] += 1
                d[y] += 1
        odd = sum(z % 2 for z in d)
        if odd % 2:
            raise ArithmeticError("odd degree count")
        a = F((-1) ** (odd // 2))
        for i, h in enumerate(d):
            if h >= 2:
                a *= u[i] ** (h // 2)
            if not a:
                break
        out[n - odd] += a
    return out


def spins(n, edges, t):
    # Uniform t. Average product (y+i*s_i/sqrt(t)) * product (1+t*s_i*s_j).
    c = [F(0)] * (n + 1)
    for s in product((1, -1), repeat=n):
        w = F(1)
        for i, j in edges:
            w *= 1 + t * s[i] * s[j]
        a = [1]
        for x in s:
            a = [i + j * x for i, j in zip([0] + a, a + [0])]
        for k in range(n % 2, n + 1, 2):
            c[k] += w * a[k] * (-1 / t) ** ((n - k) // 2)
    return [v / 2**n for v in c]


def root(poly, bits=65):
    # Real-rooted polynomial with symmetric zeros; x>=largest iff all derivatives >=0.
    if poly[-1] <= 0:
        raise ValueError("expected positive leading coefficient")
    d = len(poly) - 1
    D = lcm(*(x.denominator for x in poly))
    z = [int(x * D) for x in poly]

    def upper(x):
        a, b = x.numerator, x.denominator
        for k in range(d + 1):
            if (
                sum(
                    z[i] * comb(i, k) * a ** (i - k) * b ** (d - i)
                    for i in range(k, d + 1)
                )
                < 0
            ):
                return False
        return True

    lo, hi = F(0), F(1)
    while not upper(hi):
        hi *= 2
    for _ in range(bits):
        x = (lo + hi) / 2
        if upper(x):
            hi = x
        else:
            lo = x
    return lo, hi


def sweep(n, edges, t, order=None, bits=65):
    if order is None:
        order = list(range(n))
    if sorted(order) != list(range(n)):
        raise ValueError("invalid vertex order")
    u = [F(0)] * n
    c = tensor(n, edges, u)
    result = [root(c, bits)]
    for i in order:
        u[i] = t
        c = tensor(n, edges, u)
        result.append(root(c, bits))
    if c != spins(n, edges, t):
        raise ArithmeticError("spin disagreement")
    for i, (l, r) in enumerate(zip(result, result[1:])):
        if r[1] < l[0]:
            raise ArithmeticError(("decrease", i, l, r))
    return result


if __name__ == "__main__":
    t = F(1, 60)
    for n, edges in [
        box(1, 2),
        box(2, 2),
        (5, [(0, i) for i in range(1, 5)]),
        box(3, 2),
        box(3, 3),
    ]:
        a = sweep(n, edges, t)
        print(
            n,
            len(edges),
            "match %.11f final %.11f" % (float(a[0][0]), float(a[-1][1])),
            "strict steps",
            sum(x[1] < y[0] for x, y in zip(a, a[1:])),
        )
