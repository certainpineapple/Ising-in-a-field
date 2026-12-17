"""Exact coefficients from pinned positive sets, with no scattering histories.
No analytic input or width cut-off. For scalar fields the weights can be
rational or modular. Run with --n to check against pressure46.json.
"""

from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from itertools import product
from agler_walk import square, square_moments


def detachment(D, neighbors):
    """Find a vertex v such that D minus v is connected."""
    seed = min(D)
    queue, seen = [seed], {seed}
    for u in queue:
        for w in neighbors(u):
            if w in D and w not in seen:
                queue.append(w)
                seen.add(w)
    if len(seen) != len(D):
        raise ValueError("expected a connected plus set")
    return queue[-1]


def canonical(D, C):
    """Unrooted configurations, up to square translations and D4."""
    cells = tuple(D) + tuple(C)
    t = len(D)

    def view(i, sx, sy):
        x0 = (min if sx > 0 else max)(v[i] for v in cells)
        y0 = (min if sy > 0 else max)(v[1 - i] for v in cells)
        a = tuple((sx * (v[i] - x0), sy * (v[1 - i] - y0)) for v in cells)
        return tuple(sorted(a[:t])), tuple(sorted(a[t:]))

    a, b = min(view(i, sx, sy) for i, sx, sy in product(range(2), (-1, 1), (-1, 1)))
    return frozenset(a), frozenset(b)


class Pinned:
    def __init__(
        self, q, neighbors=square, root=(0, 0), mod=None, activities=None, symmetry=True
    ):
        self.neighbors = neighbors
        self.root = root
        self.mod = mod
        self.activities = activities
        self.symmetry = symmetry and neighbors is square and activities is None
        q = F(q)
        self.q = q if not mod else q.numerator * pow(q.denominator, -1, mod) % mod
        if not 0 < q < 1:
            raise ValueError("expect 0 < q < 1")
        self.solve = lru_cache(None)(self.solve)
        self.frame = lru_cache(180000)(canonical)
        self.step = lru_cache(80000)(self.step)

    def power(self, j):
        return pow(self.q, j, self.mod) if self.mod else self.q**j

    def weight(self, v):
        if self.activities is None:
            return 1
        a = F(self.activities[v])
        return (
            a.numerator * pow(a.denominator, -1, self.mod) % self.mod if self.mod else a
        )

    def cut_weight(self, C):
        z = self.power(sum(w not in C for v in C for w in self.neighbors(v)))
        if self.activities is not None:
            for v in C:
                z *= self.weight(v)
        return z % self.mod if self.mod else z

    def step(self, D, C):
        v = min(C)
        boundary = Counter(w for w in self.neighbors(v) if w not in D and w not in C)
        a = len(self.neighbors(v)) - 2 * sum(w in C for w in self.neighbors(v))
        choices = [(C - {v}, self.power(a) * self.weight(v))]
        for w, m in boundary.items():
            k = self.power(-2 * m) - 1
            choices += [(B | {w}, b * k) for B, b in choices]
        return D | {v}, tuple(choices)

    def coeff(self, D, C, n):
        if n < len(C):
            return 0
        if n == len(C):
            return self.cut_weight(C)
        if not D and not C:
            return 0
        if self.symmetry:
            D, C = self.frame(D, C)
        return self.solve(D, C, n)

    def solve(self, D, C, n):
        if not C:
            v = detachment(D, self.neighbors)
            R = D - {v}
            y = self.coeff(R, C, n) - self.coeff(R, frozenset([v]), n)
        else:
            E, terms = self.step(D, C)
            y = sum(b * self.coeff(E, B, n - 1) for B, b in terms if len(B) < n)
        return y % self.mod if self.mod else y

    def moments(self, n):
        return [
            self.coeff(frozenset([self.root]), frozenset(), i) for i in range(n + 1)
        ]

    def clear(self):
        for f in [self.solve, self.frame, self.step]:
            f.cache_clear()


if __name__ == "__main__":
    from argparse import ArgumentParser
    from time import perf_counter

    ap = ArgumentParser()
    ap.add_argument("--q", type=F, default=F(3, 5))
    ap.add_argument("--n", type=int, default=9)
    ap.add_argument("--mod", type=int)
    args = ap.parse_args()
    if not 1 <= args.n <= 46:
        ap.error("use 1 through 46 for series comparisons")
    w = Pinned(args.q, mod=args.mod)
    target = square_moments(args.q, min(46, args.n))
    for i in range(1, args.n + 1):
        start = perf_counter()
        y = w.moments(i)[-1]
        if i < len(target):
            t = target[i]
            if args.mod:
                t = t.numerator * pow(t.denominator, -1, args.mod) % args.mod
            if y != t:
                raise ArithmeticError((i, y, t))
        print(
            i,
            y,
            "states",
            w.solve.cache_info().currsize,
            "sec",
            round(perf_counter() - start, 4),
            flush=True,
        )
