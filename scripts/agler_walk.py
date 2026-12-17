"""Local scattering on shared binary labels. No finite temperature matrix solve.
The two factors sqrt(1-q^2) and the two uniform-order amplitudes of a
complete scattering event are combined before arithmetic; all values
are rational when q is rational. Spins 0/1 denote plus/minus.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import factorial
import json
from pathlib import Path


def square(v):
    x, y = v
    return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))


@lru_cache(maxsize=15000)
def foata(p, i):
    """Label all slots except p[i] by cycles and one sign per cycle.
    In each side of the word the new record minima start the cycles.
    """
    groups = []
    for a, c in [(p[:i], 1), (p[i + 1 :], 0)]:
        pos = 0
        while pos < len(a):
            end = pos + 1
            while end < len(a) and a[end] > a[pos]:
                end += 1
            groups.append((a[pos:end], c))
            pos = end
    groups.sort()
    return p[i], tuple(t for t, c in groups), tuple(c for t, c in groups)


def unfoata(e, cycles, colors):
    word = []
    for c in (1, 0):
        for block, b in reversed(list(zip(cycles, colors, strict=True))):
            if b == c:
                word.extend(block)
        if c == 1:
            i = len(word)
            word.append(e)
    return tuple(word), i


def add(ans, key, y):
    ans[key] = ans.get(key, 0) + y


class Walk:
    def __init__(self, q, neighbors=square, root=(0, 0), mod=None, activities=None):
        self.mod = mod
        if not 0 < F(q) < 1:
            raise ValueError("expect 0 < q < 1")
        if mod and activities is not None:

            def reduce_activity(a):
                a = F(a)
                return a.numerator * pow(a.denominator, -1, mod) % mod

            activities = (
                {k: reduce_activity(v) for k, v in activities.items()}
                if isinstance(activities, dict)
                else [reduce_activity(v) for v in activities]
            )
        self.activities = activities
        self.root = root
        if mod:
            q = F(q)
            self.q = q.numerator * pow(q.denominator, -1, mod) % mod
        else:
            self.q = F(q)
        self.neighbors = neighbors
        self.initial = (frozenset([root]), tuple(sorted(neighbors(root))), ())
        self.event = lru_cache(maxsize=60000)(self.event)
        self.back = lru_cache(maxsize=50000)(self.back)
        self.transfer = lru_cache(maxsize=30000)(self.transfer)

    def clean(self, ans):
        if self.mod:
            return {k: y % self.mod for k, y in ans.items() if y % self.mod}
        return {k: y for k, y in ans.items() if y}

    def transfer(self, state, colors, n):
        deleted, live, passive = state
        m = len(live)
        if n == 0:
            return {colors: self.q**m}
        if not live:
            return {}
        y = {}
        f = factorial(m)
        z = (1 - self.q**2) * (pow(f, -1, self.mod) if self.mod else F(1, f))
        for p in permutations(range(m)):
            for i in range(m):
                amt = z * self.q**i
                for b, val in self.event(state, colors, p, i, n).items():
                    add(y, b, amt * val)
        return self.clean(y)

    def back(self, state, colors, p, i, n):
        m = len(p)
        if n == 0:
            return {colors: self.q ** (m - 1 - i)}
        y = {}
        for j in range(i, m):
            w = -self.q if i == j else (1 - self.q**2) * self.q ** (j - i - 1)
            for b, val in self.event(state, colors, p, j, n).items():
                add(y, b, w * val)
        return self.clean(y)

    def event(self, state, colors, p, i, n):
        deleted, live, passive = state
        e, cycles, extra = foata(p, i)
        v = live[e]
        allgroups = passive + tuple(tuple(live[j] for j in c) for c in cycles)
        signs = colors + extra
        hits = [g.count(v) for g in allgroups]
        rest = [tuple(j for j in g if j != v) for g in allgroups]
        possible = [j for j, h in enumerate(hits) if h and not signs[j]]
        direct = [u for u in self.neighbors(v) if u not in deleted]
        ans = {}
        for mask in range(1 << len(possible)):
            active = {j for a, j in enumerate(possible) if mask >> a & 1}
            kept = [j for j, g in enumerate(rest) if g and j not in active]
            nxt = direct + [u for j in active for u in rest[j]]
            child = (deleted | {v}, tuple(sorted(nxt)), tuple(rest[j] for j in kept))
            pre = tuple(signs[j] for j in kept)
            weight = 1
            for j, h in enumerate(hits):
                if j in active:
                    weight *= 1 - self.q ** (2 * h)
                elif not signs[j]:
                    weight *= self.q**h
            for k in range(n):
                for post, val in self.transfer(child, pre, k).items():
                    out = list(signs)
                    for j in active:
                        out[j] = 1
                    for j, c in zip(kept, post, strict=True):
                        out[j] = c
                    field = self.activities[v] if self.activities is not None else 1
                    factor = (
                        field
                        * weight
                        * val
                        * self.q
                        ** sum(
                            h for j, h in enumerate(hits) if j not in active and out[j]
                        )
                    )
                    old = tuple(out[: len(passive)])
                    pp, ii = unfoata(e, cycles, out[len(passive) :])
                    for end, a in self.back(state, old, pp, ii, n - 1 - k).items():
                        add(ans, end, factor * a)
        return self.clean(ans)

    def moments(self, n):
        """[x^n](1/(1+x Phi(x))) from the signed returns to the root."""
        f = []
        m = [1]
        for i in range(1, n + 1):
            f.append(self.transfer(self.initial, (), i - 1).get((), 0))
            x = self.activities[self.root] if self.activities is not None else 1
            z = -x * sum(f[j] * m[i - 1 - j] for j in range(i))
            m.append(z % self.mod if self.mod else z)
        return m

    def clear(self):
        for f in [self.back, self.transfer, self.event]:
            f.cache_clear()


def exact(graph, q, origin, d, activities=None):
    """Independent spin enumeration, inhomogeneous root fixed last."""
    n = len(graph)
    A, B = [0] * n, [0] * n
    for word in product([0, 1], repeat=n):
        cost = sum(
            word[i] != word[j] for i, neigh in graph.items() for j in neigh if j > i
        )
        z = q**cost
        if activities is not None:
            for j, t in enumerate(word):
                if t:
                    z *= activities[j]
        (B if word[origin] else A)[sum(word) - word[origin]] += z
    den = A + [0]
    for j, x in enumerate(B):
        den[j + 1] += x
    m = [1]
    for i in range(1, d + 1):
        m.append(
            (A[i] if i < n else 0)
            - sum(den[j] * m[i - j] for j in range(1, min(i, n) + 1))
        )
    return m


def square_moments(q, n):
    rows = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )["rows"]
    if not 0 <= n < len(rows):
        raise ValueError("reference order out of range")
    return [1] + [
        -sum(c * q ** (2 * j) for j, c in enumerate(row)) for row in rows[1 : n + 1]
    ]


if __name__ == "__main__":
    from argparse import ArgumentParser
    from time import perf_counter

    ap = ArgumentParser()
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--q", type=F, default=F(3, 5))
    ap.add_argument("--mod", type=int)
    args = ap.parse_args()
    if not 1 <= args.n <= 46:
        ap.error("use 1 through 46 for series comparisons")
    w = Walk(args.q, mod=args.mod)
    target = square_moments(args.q, args.n)
    for i in range(1, args.n + 1):
        start = perf_counter()
        y = w.moments(i)[-1]
        t = target[i]
        if args.mod:
            t = t.numerator * pow(t.denominator, -1, args.mod) % args.mod
        if y != t:
            raise ArithmeticError((i, y, t))
        print(
            "order",
            i,
            "moment",
            y,
            "seconds",
            round(perf_counter() - start, 3),
            flush=True,
        )
