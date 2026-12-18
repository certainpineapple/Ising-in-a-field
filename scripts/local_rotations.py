"""Connected jets of one edge-sign merge on the infinite four-layer grid.

Matched closed paths have integer weights for q=A/B after replacing z by B**4*x.
Only finite light cones and finite sets of time-zero particle positions occur.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def edge(x, y):
    return (x, y) if x < y else (y, x)


class Layer:
    def __init__(self, b, c, parity=0):
        self.b, self.c = b, c
        self.parity = parity
        self.horizontal = b == c
        self.ax, self.ay = (2 * b, c) if self.horizontal else (b, 2 * c)
        self.root = ((b, 0), (b, 1)) if self.horizontal else ((0, c), (1, c))
        self.k = b + c - 1

    def cell(self, x, y):
        X, Y = x // self.ax, y // self.ay
        if (Y, X) < (0, 0):
            return X, Y, 0
        return X, Y, (x % self.ax) // self.b + (y % self.ay) // self.c

    def frozen(self, e):
        """An averaged rotation allows staying and forbids a single hop."""
        (x, y), (u, w) = e
        if x == u:
            return self.cell(x - 1, y) == self.cell(x, y)
        return self.cell(x, y - 1) == self.cell(x, y)

    def mate(self, x, i):
        u, v = x
        h, k = ((1, 0), (0, 1), (-1, 0), (0, -1))[i]
        s = 1 - 2 * ((u + v + self.parity) & 1)
        return u + s * h, v + s * k


def local_jet(q, layer, order, diagnostics=False):
    """Return [x^k] x*d/dx log(P_before/P_after), converted back to z."""
    q = F(q)
    if not 0 < q < 1:
        raise ValueError("q should lie between 0 and 1")
    if layer.k > order:
        return [F(0)] * (order + 1)
    a, b = q.numerator, q.denominator
    step = b * b - a * a
    root = layer.root
    halves = ((0, 1), (3, 2))

    @lru_cache(None)
    def gate(x, i):
        return edge(x, layer.mate(x, i))

    @lru_cache(None)
    def can_hop(e):
        return not layer.frozen(e)

    @lru_cache(None)
    def cone(x):
        sites = set()
        touched = set()
        triggers = False
        for half in halves:
            pos = {x}
            for t in half:
                for y in list(pos):
                    e = gate(y, t)
                    touched.add(e)
                    if can_hop(e):
                        pos.update(e)
                        if e == root:
                            triggers = True
            sites.update(pos)
        # Even a gate with no single hop distinguishes 11 (weight 1) from
        # two independent single stays (weight q**2).
        return frozenset(sites), triggers, frozenset(touched)

    def around(x, r):
        i, j = x
        for u in range(-r, r + 1):
            for v in range(-r + abs(u), r - abs(u) + 1):
                yield (i + u, j + v)

    @lru_cache(None)
    def neighbors(x):
        s, _, active = cone(x)
        return frozenset(
            y
            for y in around(x, 4)
            if y != x and (s & cone(y)[0] or active & cone(y)[2])
        )

    triggers = set(y for x in root for y in around(x, 1) if cone(y)[1])

    @lru_cache(None)
    def groups(x):
        """Connected components of the cone-intersection graph restricted to x."""
        left = set(x)
        answer = []
        while left:
            piece = {left.pop()}
            todo = list(piece)
            while todo:
                near = left.intersection(neighbors(todo.pop()))
                left.difference_update(near)
                piece.update(near)
                todo.extend(near)
            answer.append(tuple(sorted(piece)))
        return tuple(answer)

    def propagate(sites, half):
        paths = [(sites, 1, 0, False)]
        for t in half:
            out = []
            for occupied, weight, hops, hit in paths:
                singles = []
                common = []
                for x in occupied:
                    e = gate(x, t)
                    y = e[1] if e[0] == x else e[0]
                    if y in occupied:
                        common.append(x)
                        weight *= b
                    elif not can_hop(e):
                        common.append(x)
                        weight *= a
                    else:
                        singles.append((x, y, e == root))
                partial = [(common, weight, hops, hit)]
                for x, y, mark in singles:
                    partial = [
                        (s + [x], w * a, h, hit_) for s, w, h, hit_ in partial
                    ] + [(s + [y], w, h + 1, hit_ or mark) for s, w, h, hit_ in partial]
                out.extend(partial)
            paths = out
        result = {}
        for end, w, h, hit in paths:
            key = tuple(sorted(end))
            result.setdefault(key, []).append((w, h, hit))
        return result

    @lru_cache(None)
    def weights(sites):
        if not sites:
            return 1, 1
        parts = groups(sites)
        if len(parts) > 1:
            x, y = 1, 1
            for p in parts:
                u, v = weights(p)
                x *= u
                y *= v
            return x, y
        left, right = (propagate(sites, half) for half in halves)
        full = restricted = 0
        for key in left.keys() & right.keys():
            for w, h, hit in left[key]:
                for v, k, hit2 in right[key]:
                    assert (h + k) % 2 == 0
                    term = w * v * step ** ((h + k) // 2)
                    full += term
                    if not (hit or hit2):
                        restricted += term
        return full, restricted

    def log_derivative(poly):
        out = [0] * (order + 1)
        for k in range(1, order + 1):
            out[k] = k * poly[k] - sum(out[j] * poly[k - j] for j in range(1, k))
        return out

    @lru_cache(None)
    def on_set(sites):
        if not triggers.intersection(sites) or len(sites) < layer.k:
            return (0,) * (order + 1)
        parts = groups(sites)
        if len(parts) > 1:
            return tuple(map(sum, zip(*(on_set(p) for p in parts))))
        p, s = [1] + [0] * order, [1] + [0] * order
        changes = False
        for k in range(1, len(sites) + 1):
            for subset in combinations(sites, k):
                l, r = weights(subset)
                p[k] += l
                s[k] += r
                changes |= l != r
        if not changes:
            return (0,) * (order + 1)
        return tuple(x - y for x, y in zip(log_derivative(p), log_derivative(s)))

    totals = [0] * (order + 1)
    level = {(t,) for t in triggers}
    for k in range(1, order + 1):
        if diagnostics:
            print("support, number", k, len(level), flush=True)
        for sites in level:
            if k < layer.k:
                continue
            for j in range(layer.k, k + 1):
                sign = (-1) ** (k - j)
                for subset in combinations(sites, j):
                    values = on_set(subset)
                    for i in range(k, order + 1):
                        totals[i] += sign * values[i]
        if k < order:
            level = {
                tuple(sorted(s + (x,)))
                for s in level
                for y in s
                for x in neighbors(y)
                if x not in s
            }
    values = [F(s, b ** (4 * i)) for i, s in enumerate(totals)]
    for f in (cone, gate, can_hop, neighbors, groups, weights, on_set):
        f.cache_clear()
    return values


def layers(order):
    i = 1
    while 2 * i - 1 <= order:
        for b, c in ((i, i), (2 * i, i)):
            if b + c - 1 <= order:
                for parity in range(2 if i == b == c == 1 else 1):
                    yield Layer(b, c, parity)
        i *= 2


def density(layer):
    return F(1, (4 if layer.b == layer.c == 1 else 2) * layer.b * layer.c)


def top_derivative(q, order):
    """[z^k] z d/dz of the all-positive log determinant, per site."""
    from math import comb

    q = F(q)
    cosine = [F(1), -2 * q * q * (1 - q * q)]
    prev, cur = [F(1)], cosine[:]
    out = [F(0)]
    for k in range(1, order + 1):
        out.append(
            (-1) ** (k - 1)
            * sum(a * F(comb(2 * i, i) ** 2, 4**i) for i, a in enumerate(cur))
        )
        nxt = [F(0)] * (len(cur) + 1)
        for i, a in enumerate(cur):
            for j, b in enumerate(cosine):
                nxt[i + j] += 2 * a * b
        for i, a in enumerate(prev):
            nxt[i] -= a
        prev, cur = cur, nxt
    return out


def schur(logjet, first):
    """Taylor coefficients of the Schur function, then its real Schur parameters."""
    n = len(logjet) - 1
    d = [F(1)] + [F(0)] * n
    g = [F(0)] * (n + 1)
    for k in range(1, n + 1):
        d[k] = sum(logjet[i] * d[k - i] for i in range(1, k + 1)) / k
        g[k] = (
            d[k]
            + sum(
                d[i] * g[j] * g[k - i - j] for i in range(1, k) for j in range(1, k - i)
            )
        ) / 2
    assert not any(g[:first])
    coeff = g[first:]
    out = []
    while coeff:
        a = coeff[0]
        assert abs(a) <= 1
        out.append(a)
        if abs(a) == 1:
            assert not any(coeff[1:])
            break
        new = []
        for i, b in enumerate(coeff[1:]):
            new.append(
                (b + a * sum(coeff[j] * new[i - j] for j in range(1, i + 1)))
                / (1 - a * a)
            )
        coeff = new
    return out


def schur_bracket(params, first, z):
    """Exact endpoints for the quantity exp(L) from a finite list of Schur data."""
    z = F(z)

    def end(u):
        for a in reversed(params):
            u = (a + z * u) / (1 + a * z * u)
        h = max(F(0), u) * z**first
        return 1 + 2 * h / (1 + h * h)

    return end(F(-1)), end(F(1))


def get_jets(q, order):
    return [(layer, local_jet(q, layer, order)) for layer in layers(order)]


def projected_derivative(q, order, jets):
    values = top_derivative(q, order)
    for layer, jet in jets:
        for i, x in enumerate(jet):
            values[i] -= density(layer) * x
    return values


def schur_bounds(q, z, jets, depth=9):
    import mpmath as mp
    from rotation_bounds import bounds, penalty_range

    def num(r):
        return mp.mpf(r.numerator) / r.denominator

    K, H = -mp.log(num(q)) / 2, -mp.log(num(z)) / 2
    lo, hi = bounds(K, H, depth)
    for layer, jet in jets:
        assert layer.b * layer.c < 4**depth
        a, b = penalty_range(K, H, layer.b, layer.c)
        params = schur(jet, layer.k)
        u, v = schur_bracket(params, layer.k, z)
        lo += num(density(layer)) * (b - mp.log(num(v)))
        hi += num(density(layer)) * (a - mp.log(num(u)))
    return lo, hi


if __name__ == "__main__":
    import mpmath as mp

    with mp.workdps(34):
        q = F(1, 2)
        data = get_jets(q, 4)
        print("z d/dz", projected_derivative(q, 4, data))
        for layer, jet in data:
            print(layer.b, layer.c, layer.parity, jet, schur(jet, layer.k))
        for z in (F(1, 2), F(1, 8), F(1, 64)):
            print("z =", z)
            for i in range(1, 5):
                jets = [(l, j[: i + 1]) for l, j in data if l.k <= i]
                low, high = schur_bounds(q, z, jets)
                print(i, mp.nstr(low, 15), mp.nstr(high, 15), mp.nstr(high - low, 6))
