"""Verify the Volterra vector field on arbitrary finite graphs and on Z^2.

On finite graphs compare a direct sum over spins to the three-state edge
process. On the plane integrate the field equation coefficient by coefficient.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod, comb, factorial
from functools import lru_cache
from collections import defaultdict
from local_growth import Growth, animals, O, E, geometric, multiply, edge


def kernel(n, d):
    # x(u)^(d-1) / u^(d-1)
    return tuple(
        Q((-1) ** j * comb(d - 1, j) * 2 ** (d - 1 - j))
        for j in range(min(d, n - d + 1))
    )


class Evolution(Growth):
    def _branch_u(self, n, a, b, A):
        # b=None sums all endpoints of the selected parity paths.
        out = [Q(0)] * n
        for d, labels, outer, edges in animals(a, b, A, n):
            self.units += 1
            c = self.weight(d, labels, outer, 1)
            if not c:
                continue
            cap = n - d
            base = kernel(n, d)
            if cap:
                B = A
                R = (Q(1),)
                for f in reversed(edges):
                    B = B | {f}
                    R = multiply(R, geometric(self.L(cap, *f, B), self.p), cap)
                base = multiply(base, multiply(R, R, cap), cap)
                if b is not None:
                    base = multiply(base, self.F(cap, b, B), cap)
            for j, v in enumerate(base):
                out[d - 1 + j] += c * v
        return tuple(out)

    def _bond(self, n, a, b, A):
        v = self._branch_u(n, a, b, A)
        w = self._branch_u(n, b, a, A)
        return (Q(0),) + tuple((v[j] + w[j]) / (j + 1) for j in range(n))

    def _root(self, n, a, A):
        v = self._branch_u(n, a, None, A)
        return (Q(1),) + tuple(-v[j] / (j + 1) for j in range(n))

    def magnetization(self, n, a=O, A=frozenset()):
        # Here F is the raw magnetization as a function of u, not M/t.
        return self.F(n, a, A)


def change(row, mag):
    """From x^n to (u(2-u))^n, with optional (1-u) factor."""
    a = [Q(0)] * len(row)
    for n, c in enumerate(row):
        for j in range(min(n + 1, len(row) - n)):
            a[n + j] += c * (-1) ** j * comb(n, j) * 2 ** (n - j)
    return tuple(v - (a[k - 1] if mag and k else 0) for k, v in enumerate(a))


def check_plane(q, n):
    from pressure_correlation import derivatives
    from matching_moments import moments

    g = Evolution(q)
    m = g.magnetization(n)
    l = g.L(n)
    true = change(moments(q, n), True)
    _, u0, u1, *_ = derivatives(q, n)
    bond = change([a - b for a, b in zip(u0, u1)], False)
    if m != true or l != bond:
        raise ArithmeticError(("plane", m, true, l, bond))
    return m, l, g.report()


def finite(N, edges, u):
    """All site and all unordered pair derivatives checked from scratch."""
    t = 1 - Q(u)
    if not 0 < t <= 1:
        raise ValueError("u in [0,1)")
    x = 1 - t * t
    V = range(N)
    W = {edge(i, j): Q(q) for i, j, q in edges}
    if not all(0 < q <= 1 for q in W.values()):
        raise ValueError("edge parameters")
    full = frozenset(W)

    @lru_cache(None)
    def spin(A, S):
        z = dz = r = dr = Q(0)
        for sigma in product((-1, 1), repeat=N):
            bonds = prod(W[a, b] for a, b in A if sigma[a] != sigma[b])
            k = sigma.count(1)
            s = (1 + t) / 2
            weight = s**k * (1 - s) ** (N - k)
            slope = Q(0)
            if k:
                slope -= k * s ** (k - 1) * (1 - s) ** (N - k) / 2
            if N - k:
                slope += (N - k) * s**k * (1 - s) ** (N - k - 1) / 2
            sign = prod(sigma[i] for i in S)
            z += weight * bonds
            dz += slope * bonds
            r += sign * weight * bonds
            dr += sign * slope * bonds
        return r / z, (dr * z - r * dz) / (z * z)

    @lru_cache(None)
    def coefficients(a):
        keys = tuple(full)
        out = defaultdict(Q)
        for colors in product(range(3), repeat=len(keys)):
            B = [e for e, l in zip(keys, colors) if l]
            D = {a}
            while True:
                old = len(D)
                for i, j in B:
                    if i in D or j in D:
                        D.update((i, j))
                if len(D) == old:
                    break
            S = set()
            v = Q(1)
            for e, l in zip(keys, colors):
                q = W[e]
                v *= (q, (1 - q) ** 2 / 2, (1 - q * q) / 2)[l]
                if e[0] in D and l == 2:
                    S.symmetric_difference_update(e)
            if S and not (len(S) == 2 and a in S):
                continue
            out[frozenset(D)] += v / 2 ** (len(D) - 1)
        return out

    @lru_cache(None)
    def delete(D):
        A = full
        r = Q(1)
        for f in sorted(full, reverse=True):
            if D.intersection(f):
                A = A - {f}
                L = 1 - spin(A, f)[0]
                r /= 1 - (1 - W[f]) * L / 2
        return A, r

    def sum_components(a, b=None):
        val = bound = Q(0)
        for D, c in coefficients(a).items():
            if b in D:
                continue
            A, R = delete(D)
            if b is not None:
                c *= spin(A, (b,))[0]
            val += c * R * R * x ** (len(D) - 1)
            bound += c * R * R * ((1 + x) / 2) ** (len(D) - 1)
        if bound > 2 / t:
            raise ArithmeticError(("cap", a, b, bound))
        return val

    count = 0
    for a in V:
        if spin(full, (a,))[1] != -sum_components(a):
            raise ArithmeticError(("site", a))
        count += 1
        for b in range(a + 1, N):
            if -spin(full, (a, b))[1] != sum_components(a, b) + sum_components(b, a):
                raise ArithmeticError(("bond", a, b))
            count += 1
    return count


def bounds(t, k, D):
    """Truncation errors with an elementary upper bound for exp b."""
    t = Q(t)
    if not 0 < t <= 1 or k < 1 or D < 1:
        raise ValueError("parameters")
    x = 1 - t * t
    rho = 2 * x / (1 + x)
    b = 34 * x / (t * t)
    j = 0
    while 4 * b > (1 << j):
        j += 1
    # exp(v) <= 1+v/(1-v) for 0<=v<1.
    if j > 18:
        raise ValueError("bound too conservative for such small fields")
    large = (1 - b / (1 << j)) ** (-(1 << j))
    err = b**k / factorial(k) + rho**D * (large - 1) / 17
    return err, err / (1 + t)


def examples():
    G = [(0, 1, "1/7"), (1, 2, "1/2"), (0, 2, "3/4")]
    H = [(0, 1, "1/3"), (1, 2, "2/3"), (2, 3, "3/4"), (0, 3, "5/7"), (1, 3, "4/9")]
    return sum(
        finite(n, E, u)
        for n, E in [(3, G), (4, H), (4, G[:2])]
        for u in [Q(0), Q(1, 8), Q(2, 5), Q(19, 20)]
    )


if __name__ == "__main__":
    print("finite graph derivative checks", examples())
    m, l, stats = check_plane(Q(2, 5), 5)
    print("plane M(u)", m)
    print("plane L(u)", l)
    print("sites bonds components", stats)
    print("bounds t=99/100 k=12 D=9", *[float(v) for v in bounds(Q(99, 100), 12, 9)])
