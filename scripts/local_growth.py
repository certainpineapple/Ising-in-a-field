"""Generate F and L coefficients by positive local expansions on Z^2.

Growth uses a marked site or bond and a finite set of erased edges.
It constructs the coefficients from the adjacency rule with rational arithmetic.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from collections import Counter

O = (0, 0)
E = (1, 0)
dirs = (E, (0, 1), (-1, 0), (0, -1))


def edge(a, b):
    return (a, b) if a < b else (b, a)


@lru_cache(None)
def adjacent(a):
    x, y = a
    return tuple(((x + i, y + j), edge(a, (x + i, y + j))) for i, j in dirs)


def multiply(a, b, n):
    out = [Q(0)] * (n + 1)
    for i, c in enumerate(a[: n + 1]):
        if c:
            for j, d in enumerate(b[: n + 1 - i]):
                if d:
                    out[i + j] += c * d
    return tuple(out)


def geometric(L, p):
    """1/(1-p L)."""
    out = [Q(1)]
    for j in range(1, len(L)):
        out.append(p * sum(L[i] * out[j - i] for i in range(1, j + 1)))
    return tuple(out)


def distance(v, o):
    return abs(v[0] - o[0]) + abs(v[1] - o[1])


def canonical(a, b, A, n):
    # For every nontrivial factor of order m the relevant edges have an
    # endpoint at l1 distance <= m-1 from some marked point.
    if b is None:

        def shift(v):
            return v[0] - a[0], v[1] - a[1]

        return frozenset(
            edge(shift(x), shift(y))
            for x, y in A
            if distance(x, a) < n or distance(y, a) < n
        )
    dx, dy = b[0] - a[0], b[1] - a[1]
    if abs(dx) + abs(dy) != 1:
        raise ValueError("marked bond")

    def shift(v):
        i, j = v[0] - a[0], v[1] - a[1]
        return i * dx + j * dy, j * dx - i * dy

    return frozenset(
        edge(shift(x), shift(y))
        for x, y in A
        if min(distance(x, a), distance(y, a), distance(x, b), distance(y, b)) < n
    )


@lru_cache(None)
def patterns(n, internal):
    """Positive monomials grouped by unused/even/odd internal bond counts.
    Internal bonds are recorded by indices in a list starting at the root.
    """
    counts = [Counter(), Counter()]
    for modes in product(range(3), repeat=len(internal)):
        unused = modes.count(0)
        if len(internal) - unused < n - 1:
            continue
        vertices = list(range(n))
        parity = 0
        for mode, (a, b) in zip(modes, internal):
            if mode:
                i, j = vertices[a], vertices[b]
                if i != j:
                    vertices = [i if k == j else k for k in vertices]
                if mode == 2:
                    parity ^= (1 << a) | (1 << b)
        if len(set(vertices)) > 1:
            continue
        # The odd set is empty for T(root,root), or {root,j}.
        if parity and not (parity & 1 and parity.bit_count() == 2):
            continue
        key = (unused, modes.count(1), modes.count(2))
        counts[1][key] += 1
        if not parity:
            counts[0][key] += 1
    return counts


def animals(a, b, A, n):
    layer = {frozenset((a,))}
    for d in range(1, n + 1):
        more = set()
        for D in layer:
            interior = []
            boundary = []
            for v in D:
                for w, f in adjacent(v):
                    if f in A:
                        continue
                    if w in D:
                        if v < w:
                            interior.append(f)
                    else:
                        boundary.append(f)
                        if d < n and w != b:
                            more.add(D | {w})
            nodes = (a, *sorted(D - {a}))
            idx = {v: i for i, v in enumerate(nodes)}
            labels = tuple(sorted(edge(idx[u], idx[v]) for u, v in interior))
            yield d, labels, len(boundary), sorted(interior + boundary)
        layer = more


class Growth:
    def __init__(self, q, prune=True):
        self.q = Q(q)
        if not 0 <= self.q <= 1:
            raise ValueError("q")
        self.p = (1 - self.q) / 2
        self.prune = prune
        self.units = 0
        self.root = lru_cache(None)(self._root)
        self.bond = lru_cache(None)(self._bond)
        self.weight = lru_cache(None)(self._weight)

    def check_order(self, n):
        if type(n) != int or n < 0:
            raise ValueError("non-negative integer order")

    def _weight(self, d, edges, outer, tag):
        select = patterns(d, edges)[tag]
        q = self.q
        return (
            q**outer
            * sum(
                c * q**u * ((1 - q) ** 2 / 2) ** v * ((1 - q * q) / 2) ** w
                for (u, v, w), c in select.items()
            )
            / 2 ** (d - 1)
        )

    def F(self, n, a=O, A=frozenset()):
        self.check_order(n)
        if n == 0:
            return (Q(1),)
        if self.prune:
            return self.root(n, O, canonical(a, None, A, n))
        return self.root(n, a, A)

    def L(self, n, a=O, b=E, A=frozenset()):
        self.check_order(n)
        if n == 0:
            return (Q(0),)
        if self.prune:
            return self.bond(n, O, E, canonical(a, b, A, n))
        return self.bond(n, a, b, A)

    def branch(self, n, a, b, A, tag):
        out = [Q(0)] * (n + 1)
        for d, labels, boundary, edges in animals(a, b, A, n):
            self.units += 1
            value = self.weight(d, labels, boundary, tag)
            if not value:
                continue
            cap = n - d
            if cap == 0:
                out[d] += value
                continue
            B = A
            R = (Q(1),)
            for e in edges:
                B = B | {e}
                L = self.L(cap, *e, B)
                R = multiply(R, geometric(L, self.p), cap)
            term = multiply(multiply(R, R, cap), self.F(cap, b, B), cap)
            for j, v in enumerate(term):
                out[d + j] += value * v
        return tuple(out)

    def _bond(self, n, a, b, A):
        left = self.branch(n, a, b, A, 1)
        right = self.branch(n, b, a, A, 1)
        return (Q(0),) + tuple((left[j] + right[j]) / (2 * j) for j in range(1, n + 1))

    def _root(self, n, a, A):
        out = [Q(1)] + [Q(0)] * n
        # Attach the missing bonds of a in a deterministic order.
        pending = [item for item in adjacent(a) if item[1] not in A]
        B = A | {e for _, e in pending}
        for b, e in pending:
            z = self.branch(n, a, b, B, 0)
            R = geometric(self.L(n - 1, a, b, B), self.p)
            for j, v in enumerate(multiply(z, R, n)):
                out[j] += self.p * v
            B = B - {e}
        return tuple(out)

    def report(self):
        return (
            self.root.cache_info().currsize,
            self.bond.cache_info().currsize,
            self.units,
        )


def compare(q, n):
    from matching_moments import moments
    from pressure_correlation import derivatives

    model = Growth(q)
    f = model.F(n)
    l = model.L(n)
    if list(f) != moments(q, n):
        raise ArithmeticError("magnetization")
    A, U0, U1, *_ = derivatives(q, max(2, n))
    if list(l) != [a - b for a, b in zip(U0, U1)][: n + 1]:
        raise ArithmeticError("bond")
    return f, l, model.report()


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--q", type=Q, default=Q(2, 5))
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.n < 1:
        ap.error("order")
    if args.check and not (0 < args.q < 1 and args.n <= 46):
        ap.error("checking uses 0 < q < 1 and n <= 46")
    if args.check:
        f, l, stat = compare(args.q, args.n)
    else:
        m = Growth(args.q)
        f, l = m.F(args.n), m.L(args.n)
        stat = m.report()
    print("q", args.q, "F states L states terms", *stat)
    for i, (a, b) in enumerate(zip(f, l)):
        print(i, a, b)
