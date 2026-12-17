"""Exact polynomial checks of the two-copy identities, by direct spin sums in X."""

from itertools import product, combinations
from fractions import Fraction as F
from functools import lru_cache
from math import prod, comb
from pressure_inverse import add, times


def subsets(v):
    for k in range(len(v) + 1):
        yield from map(frozenset, combinations(sorted(v), k))


def connected(v, e):
    seen = {min(v)}
    while True:
        z = seen | {b for a, b in e if a in seen} | {a for a, b in e if b in seen}
        if z == seen:
            return len(z) == len(v)
        seen = z


class CheckGraph:
    def __init__(self, n, edges):
        self.V = frozenset(range(n))
        self.q = {(a, b): F(q) for a, b, q in edges}
        if len(self.q) != len(edges) or not all(
            a < b < n and a >= 0 and 0 < q <= 1 for (a, b), q in self.q.items()
        ):
            raise ValueError("simple graph with ordered ends required")

    @lru_cache(None)
    def zz(self, V, marks=()):
        # Sum with optional inserted spins. All positive state weight is one.
        z = [F(0)] * (len(V) + 1)
        for s in subsets(V):
            q = prod(
                t
                for (a, b), t in self.q.items()
                if a in V and b in V and ((a in s) != (b in s))
            )
            z[len(s)] += (-1) ** sum(i in s for i in marks) * q
        return z

    @lru_cache(None)
    def T(self, D, i, j):
        e = [p for p in self.q if set(p) <= D]
        total = F(0)
        for inds in subsets(range(len(e))):
            edges = [e[k] for k in inds]
            if not connected(D, edges):
                continue
            for s in subsets(D):
                total += (-1) ** ((i in s) + (j in s)) * prod(
                    self.q[a, b] ** (1 if ((a in s) != (b in s)) else -1) - 1
                    for a, b in edges
                )
        return total / 2 ** len(D)

    def compare(self, i, a, b=None):
        # Multiply by Z^2 and, in the derivative case, by t.
        v = self.V
        marks = (a,) if b is None else (a, b)
        left = add(
            times(self.zz(v, (i,) + marks), self.zz(v)),
            times(self.zz(v, (i,)), self.zz(v, marks)),
            -1,
        )
        right = [F(0)] * len(left)
        cases = [(a, b)] if b is None else [(a, b), (b, a)]
        for j, k in cases:
            for D in subsets(v):
                if i not in D or j not in D or k in D:
                    continue
                rest = v - D
                q = prod(w for (r, s), w in self.q.items() if r in D or s in D)
                T = self.T(D, i, j)
                if T < 0:
                    raise ArithmeticError("orientation sign")
                term = times(self.zz(rest), self.zz(rest, () if k is None else (k,)))
                right = add(right, [0] * len(D) + term, 2 ** (len(D) + 1) * q * T)
        if left != right:
            raise ArithmeticError((i, a, b, left, right))

    def check(self):
        for i in self.V:
            for a in self.V:
                self.compare(i, a)
            for a, b in self.q:
                self.compare(i, a, b)
        return len(self.V) * (len(self.V) + len(self.q))


def multivariate(n, edges, order, i=0, j=1):
    """Recover all coefficients of F_i,U_ij,L_ij from the interpolation grid
    w_e=1+u_e=1,...,order+1. Differentiate the recovered polynomial for the bond test.
    Uses clearings product w_e^order and variable x/4.
    """
    from matching_moments import power
    from pressure_inverse import divide
    from math import factorial

    if n < 1 or order < 1:
        raise ValueError("parameters")
    V = frozenset(range(n))
    polys = {}
    # C = 1+X is Catalan. X=(x/4)*C^2.
    cat = [comb(2 * k, k) // (k + 1) for k in range(order + 1)]
    subs = [[0] * j + power(cat, 2 * j, order - j) for j in range(min(n, order) + 1)]

    def transform(p):
        a = [F(0)] * (order + 1)
        for row, v in zip(subs, p):
            a = add(a, row, v)
        return a

    def quotient(p, z):
        a = []
        for l, v in enumerate(p):
            a.append(v - sum(a[l - k] * z[k] for k in range(1, l + 1)))
        return a

    def num(mark, w):
        r = [F(0)] * (n + 1)
        for S in subsets(V):
            val = prod(k for k, (a, b) in zip(w, edges) if (a in S) != (b in S))
            r[len(S)] += F((-1) ** sum(x in S for x in mark), val)
        return r

    for u in product(range(order + 1), repeat=len(edges)):
        w = [a + 1 for a in u]
        z = transform(num((), w))
        m = quotient(transform(num((i,), w)), z)
        h = quotient(transform(num((j,), w)), z)
        p = quotient(transform(num((i, j), w)), z)
        g = quotient(m, [1] + [-2 * cat[k - 1] for k in range(1, order + 1)])
        v = p[-1] - times(m, h)[order]
        den = prod(w) ** order
        c = [den * a for a in (g[-1], v, -p[-1])]
        if any(t.denominator != 1 for t in c):
            raise ArithmeticError("nonintegral evaluation")
        polys[u] = [int(t) for t in c]
    # Invert the independent integer grids by exact Newton differences.
    for axis in range(len(edges)):
        for u in list(polys):
            if u[axis]:
                continue
            line = [u[:axis] + (r,) + u[axis + 1 :] for r in range(order + 1)]
            old = [polys[t] for t in line]
            b = [1]
            col = [[0] * 3 for _ in range(order + 1)]
            for l in range(order + 1):
                v = divide(old[0], factorial(l))
                for r, c in enumerate(b):
                    col[r] = add(col[r], v, c)
                b = times(b, [-l, 1])
                old = [add(y, x, -1) for x, y in zip(old, old[1:])]
            for k, t in enumerate(line):
                polys[t] = col[k]
    count = [0, 0, 0, 0]
    for u, v in polys.items():
        for idx, x in enumerate(v):
            if x < 0 or (x and sum(u) < order - (idx != 0)):
                raise ArithmeticError(("coefficient", u, idx, x))
            count[idx] += int(x != 0)
        for l, r in enumerate(u):
            # Half the derivative with respect to the l-th edge coupling.
            val = (r - order) * v[0]
            if r < order:
                val += (r + 1) * polys[u[:l] + (r + 1,) + u[l + 1 :]][0]
            if val < 0 or (val and (sum(u) < order - 1 or r == order)):
                raise ArithmeticError(("derivative", l, u, val))
            count[3] += int(val != 0)
    return count


def examples():
    graphs = [
        (3, [(0, 1, "1/7"), (0, 2, "2/3"), (1, 2, "4/5")]),
        (4, [(0, 1, 1), (1, 2, "4/9"), (0, 3, "5/8"), (2, 3, "9/10"), (1, 3, "1/6")]),
        (
            5,
            [(0, 1, "1/9"), (1, 2, "3/4"), (2, 3, "3/7"), (0, 3, "2/5"), (3, 4, "1/2")],
        ),
        (5, [(0, 1, "7/8"), (0, 2, "1/2"), (3, 4, "2/7")]),
    ]
    return sum(CheckGraph(n, edges).check() for n, edges in graphs)


if __name__ == "__main__":
    print("polynomial identities", examples())
    for n, e, k in [
        (3, [(0, 1), (1, 2), (0, 2)], 4),
        (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3),
    ]:
        print(
            n,
            "vertices, order",
            k,
            "positive monomials F U L dF",
            multivariate(n, e, k),
        )
