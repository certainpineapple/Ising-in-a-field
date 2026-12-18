"""Independent finite checks of the ghost complement and FK disintegration.
q_e=exp(-2K_e), X_i=exp(-2H_i); use exact fractions throughout.
"""

from fractions import Fraction as F
from itertools import product
from math import prod
from collections import defaultdict
from functools import lru_cache


def subsets(a):
    b = a
    while True:
        yield b
        if b == 0:
            return
        b = (b - 1) & a


def bits(a):
    return [i for i in range(a.bit_length()) if (a >> i) & 1]


def spin_law(vertices, edges, fields):
    ee = [(i, j, q) for i, j, q in edges if vertices >> i & 1 and vertices >> j & 1]
    w = {
        s: prod((q for i, j, q in ee if ((s >> i) ^ (s >> j)) & 1), start=F(1))
        * prod((fields[j] for j in bits(s)), start=F(1))
        for s in subsets(vertices)
    }
    z = sum(w.values())
    norm = (
        z
        * z
        / (
            4 ** vertices.bit_count()
            * prod(q for i, j, q in ee)
            * prod(fields[i] for i in bits(vertices))
        )
    )
    return norm, {x: y / z for x, y in w.items()}


def xor(prob):
    ans = defaultdict(F)
    for a, p in prob.items():
        for b, t in prob.items():
            ans[a ^ b] += p * t
    return dict(ans)


def moment(prob, mask):
    return sum(((-1) ** ((s & mask).bit_count()) * p for s, p in prob.items()), F(0))


def components(vertices, bonds):
    sets = [1 << i for i in bits(vertices)]
    for i, j in bonds:
        e = (1 << i) | (1 << j)
        sets = [s for s in sets if not s & e] + [sum(s for s in sets if s & e)]
    return sets


def current_graph(edges, fields, x, y):
    """Total edge multiplicities classified as absent, positive even, odd.
    Every connected component contributes one free binary factor.
    """
    n = len(fields)
    data = [(i, j, q) for i, j, q in edges if q != 1] + [
        (i, n, v) for i, v in enumerate(fields) if v != 1
    ]
    full = (1 << (n + 1)) - 1
    dist = defaultdict(F)
    same = F(0)
    wx = [(1, (q + 1 / q) / 2 - 1, (1 / q - q) / 2) for i, j, q in data]
    for cfg in product(range(3), repeat=len(data)):
        odd = 0
        bonds = []
        for s, (i, j, _) in zip(cfg, data):
            if s:
                bonds.append((i, j))
            if s == 2:
                odd ^= (1 << i) | (1 << j)
        if odd:
            continue
        cc = components(full, bonds)
        wt = prod((w[s] for w, s in zip(wx, cfg)), start=F(1)) / 2 ** (n + 1 - len(cc))
        v = full ^ next(a for a in cc if a >> n & 1)
        dist[v] += wt
        if v >> x & 1 and any(c >> x & 1 and c >> y & 1 for c in cc):
            same += wt
    z = sum(dist.values())
    return z, {v: w / z for v, w in dist.items() if w}, same / z


def fk_connection(s, edges, x, y):
    if not (s >> x & 1 and s >> y & 1):
        return F(0)
    data = [(i, j, 1 / q**2 - 1) for i, j, q in edges if s >> i & 1 and s >> j & 1]
    z = num = F(0)
    for mask in range(1 << len(data)):
        active = [data[i] for i in bits(mask)]
        cc = components(s, [(i, j) for i, j, w in active])
        weight = (1 << len(cc)) * prod(w for i, j, w in active)
        z += weight
        if any(b >> x & 1 and b >> y & 1 for b in cc):
            num += weight
    return num / z


def verify(edges, fields, x, y, enumerate_current=True):
    n = len(fields)
    a = (1 << n) - 1
    xy = (1 << x) | (1 << y)

    @lru_cache(None)
    def at(v):
        return spin_law(v, edges, fields)

    @lru_cache(None)
    def zero(v):
        return spin_law(v, edges, [F(1)] * n)

    @lru_cache(None)
    def wired(v):
        return at(v)[0] - sum(zero(b)[0] * wired(v ^ b) for b in subsets(v) if b)

    z, law = at(a)
    U = moment(law, xy) - moment(law, 1 << x) * moment(law, 1 << y)
    mix = defaultdict(F)
    mu = {}
    m1 = m2 = F()
    fk = lru_cache(None)(lambda s: fk_connection(s, edges, x, y))
    for v in subsets(a):
        zv, sv = zero(v)
        p = zv * wired(a ^ v) / z
        assert p >= 0
        if not p:
            continue
        mu[v] = p
        uv = moment(sv, xy) if v & xy == xy else F(0)
        m1 += p * uv
        m2 += p * uv**2
        m = xor(sv)
        for s, ps in m.items():
            mix[s] += p * ps
        assert sum(ps * fk(s) for s, ps in m.items()) == uv / 2
    assert sum(mu.values()) == 1 and mix == xor(law)
    assert U == m1 and U**2 <= m2 <= U
    if enumerate_current:
        assert current_graph(edges, fields, x, y) == (z, mu, m2)
    g = lambda j: sum(p for v, p in mu.items() if v & j == j)
    cov = g(xy) - g(1 << x) * g(1 << y)
    assert cov == 2 * moment(law, 1 << x) * moment(law, 1 << y) * U + U**2 - m2
    return U, m2, cov


def energy_covariance(edges, fields, e, f):
    """Energy covariance identity checked on all active subgraphs of a finite graph."""
    n = len(fields)
    full = (1 << n) - 1
    assert len(set((*e, *f))) == 4

    @lru_cache(None)
    def stats(v):
        return spin_law(v, edges, fields)

    norm, prob = stats(full)
    em, fm = (sum(1 << i for i in p) for p in (e, f))
    direct = moment(prob, em | fm) - moment(prob, em) * moment(prob, fm)
    ans = F(0)
    for cfg in product(range(3), repeat=len(edges)):
        used = odd = 0
        active = []
        weight = F(1)
        for s, (i, j, q) in zip(cfg, edges):
            if not s:
                continue
            mask = (1 << i) | (1 << j)
            used |= mask
            active.append((i, j))
            if s == 2:
                odd ^= mask
                weight *= (1 / q - q) / 2
            else:
                weight *= (1 / q + q) / 2 - 1
        if not weight or odd.bit_count() != 2 or not odd & em or not odd & fm:
            continue
        if used & ((em | fm) ^ odd) or len(components(used, active)) != 1:
            continue
        ratio, sub = stats(full ^ used)
        a, b = em & ~odd, fm & ~odd
        ans += (
            weight
            * ratio
            / norm
            / (1 << used.bit_count())
            * (moment(sub, a | b) + moment(sub, a) * moment(sub, b))
        )
    assert ans == direct
    return ans


if __name__ == "__main__":
    ring = [(0, 1, F(1, 2)), (1, 2, F(1, 2)), (2, 3, F(1, 2)), (3, 0, F(1, 2))]
    for X in (F(1), F(1, 2), F(1, 3)):
        u, v, c = verify(ring, [X] * 4, 0, 2)
        print("X", X, "first", u, "second", v, "covariance", c)
