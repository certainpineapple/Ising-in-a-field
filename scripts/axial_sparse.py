"""Small exact tests of the horizontal excitation expansion around the hot end.

For short rectangles, compare spin and bond enumeration. These verification
routines do not implement the asymptotic sparse-separator optimization.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb

from rational_functions import rational_root


def chain(z, Y):
    z, Y = F(z), F(Y)
    d = rational_root((1 - z) ** 2 + 4 * z * Y)
    return (1 - z) / d, (1 + z - d) / (1 + z + d)


def spin_sum(w, h, u, v, m):
    """Stationary row convention: P(a,b) = v*delta_ab + (1-v)*pi(b)."""

    def pi(s):
        return (1 + m * s) / 2

    ans = F(0)
    for s in product((1, -1), repeat=w * h):
        term = F(1)
        for i, t in enumerate(s):
            term *= pi(t) if not i % w else (1 - v) * pi(t) + v * int(t == s[i - 1])
            if i >= w:
                term *= 1 + u * t * s[i - w]
        ans += term
    return ans


@lru_cache(None)
def bond_table(w, h, m, order):
    """[u^j v^k] rectangular partition polynomial, by explicit active sets."""
    if min(w, h) < 1:
        return {(0, 0): F(1)}
    edges = [(i, i + 1, 0) for i in range(w * h) if i % w != w - 1]
    edges += [(i, i + w, 1) for i in range(w * (h - 1))]
    S = ((m, F(1)), (1 - m * m, -m))
    out = {(0, 0): F(1)}
    for count in range(1, min(len(edges), order) + 1):
        for selected in combinations(edges, count):
            left, right, odd = 0, 0, 0
            j = 0
            for a, b, d in selected:
                if d:
                    odd ^= (1 << a) | (1 << b)
                    j += 1
                else:
                    right |= 1 << a
                    left |= 1 << b
            if (left ^ right) & ~odd:
                continue
            x = F(1)
            while odd:
                bit = odd & -odd
                x *= S[int(bool(left & bit))][int(bool(right & bit))]
                odd ^= bit
            key = j, count - j
            out[key] = out.get(key, F(0)) + x
    return {k: v for k, v in out.items() if v}


def log_table(t, order):
    """Bivariate coefficients via degree times log(P)."""
    ans = {}
    for n in range(1, order + 1):
        for j in range(n + 1):
            k = n - j
            s = n * t.get((j, k), F(0))
            for (a, b), c in ans.items():
                if a <= j and b <= k:
                    s -= (a + b) * c * t.get((j - a, k - b), F(0))
            if s:
                ans[j, k] = s / n
    return ans


def plane(m, order):
    """Finite-lattice combination using connected supports of at most order bonds."""
    out = {}
    for i in range(4):
        d = order + 2 - i
        for w in range(1, d):
            row = log_table(bond_table(w, d - w, m, order), order)
            for key, c in row.items():
                out[key] = out.get(key, F(0)) + (-1) ** i * comb(3, i) * c
    return {k: v for k, v in out.items() if v}


if __name__ == "__main__":
    for z, Y in ((F(-1, 5), F(427, 2704)), (F(1, 5), F(2277, 2704))):
        m, v = chain(z, Y)
        u = F(2, 11)
        for w, h in ((3, 2), (2, 3), (3, 3)):
            table = bond_table(w, h, m, 2 * w * h - w - h)
            total = sum(a * u**j * v**k for (j, k), a in table.items())
            if total != spin_sum(w, h, u, v, m):
                raise ArithmeticError("different rectangular partition functions")
        print("m,v", m, v, "rectangles verified, G_{jk} through 4", plane(m, 4))
