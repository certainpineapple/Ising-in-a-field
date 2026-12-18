"""Exact series checks and small graph enumeration for the five-torus identities."""

from fractions import Fraction as F
from itertools import combinations
from projection_bounds import orbits, row_transfer
from check_projection import exact, log_coeff, plane
from five_tori import first_coefficient, weights


def diagonal_strip(n, h, q, order):
    """Positive ends, h diagonal rows. Integer encoding of powers of X.
    Within each row eliminate old spins while retaining the first until closure.
    """
    a, b = q.numerator, q.denominator
    N = 1 << n
    y = 2 * n * (h + 1)
    den = b**y
    shift = n * h + den.bit_length() + 1
    block = 1 << shift
    mask = (1 << ((order + 1) * shift)) - 1
    aa, ab, bb = a * a, a * b, b * b
    v = [1] + [0] * (N - 1)
    field = [shift * s.bit_count() for s in range(N)]
    pairs = [[(i, i + 2**k) for i in range(N) if not i >> k & 1] for k in range(n)]
    for _ in range(h):
        ret = [0] * N
        for first in (0, 1):
            z = [v[i] if i & 1 == first else 0 for i in range(N)]
            for k, part in enumerate(pairs):
                for i, j in part:
                    r, t = z[i], z[j]
                    other = (i >> (k + 1)) & 1 if k + 1 < n else first
                    if other:
                        z[i], z[j] = ab * r + aa * t, ab * r + bb * t
                    else:
                        z[i], z[j] = bb * r + ab * t, aa * r + ab * t
            ret = [r + t for r, t in zip(ret, z)]
        v = [(r << s) & mask for r, s in zip(ret, field)]
    z = sum(
        c * a ** (2 * i.bit_count()) * b ** (2 * n - 2 * i.bit_count())
        for i, c in enumerate(v)
    )
    return log_coeff(
        [F((z >> (shift * k)) & (block - 1), den) for k in range(order + 1)]
    )


def plane_strip(q, d):
    w = d // 2 + 1
    a, b = (diagonal_strip(w, h, q, d) for h in (d + 1, d))
    return tuple((x - y) / w for x, y in zip(a, b))


def series_traces(m, q, order):
    """Keep order+1 digits of traces with a carry-free common radix."""
    b = q.denominator
    shift = 4 * m * m + (b ** (8 * m * m)).bit_length() + 1
    block = 1 << shift
    mask = (1 << ((order + 1) * shift)) - 1
    axial, diag, den = row_transfer(m, q, F(block))
    vals = {k: 0 for k in weights}
    for state, mult in orbits(m):
        start = [0] * (1 << m)
        start[state] = 1
        for name, step in (("R", axial), ("D", diag)):
            v = start
            for j in range(1, 5):
                for _ in range(m):
                    v = [y & mask for y in step(v)]
                key = name + str(j)
                if key in vals:
                    vals[key] += mult * v[state]
    ans = {}
    for k, z in vals.items():
        h = m * int(k[1])
        c = [F((z >> (i * shift)) & (block - 1), den**h) for i in range(order + 1)]
        ans[k] = tuple(t / (m * h) for t in log_coeff(c))
    return ans


def difference(m, q, order=None):
    d = 3 * m
    n = d if order is None else order
    ref = plane_strip(q, n)
    if n <= 10:
        assert tuple(plane(n, q)) == ref
    out = [-x for x in ref]
    series = series_traces(m, q, n)
    for k, w in weights.items():
        data = series[k]
        if m == 3:
            assert data == exact(
                m, int(k[1]) * m, q, n, "torus" if k[0] == "R" else "diagonal"
            )
        out = [a + w * b for a, b in zip(out, data)]
    return out


def check_series(m, q):
    a = difference(m, q)
    assert not any(a[:-1]), [(j, x) for j, x in enumerate(a[:-1]) if x]
    assert a[-1] == -first_coefficient(m, q), (m, q, a[-1])
    return a[-1] / (q * q * (1 - q * q)) ** (3 * m)


def basegraph(m, diag):
    """Graph in the coordinate window 0<=x<m,0<=y<2m."""

    def index(x, y):
        return ((y - (x // m) * m * diag) % (2 * m)) * m + x % m

    V = range(2 * m * m)
    edges = []
    for a in V:
        x, y = a % m, a // m
        for dx, dy in ((1, 0), (0, 1)):
            edges.append((a, index(x + dx, y + dy), dx, dy))
    return V, edges


def rank_count_3(diag):
    """Induced graphs at m=3 with no repeated positions.
    Classify all spanning full-winding subgraphs by vertex and edge count.
    """
    m = 3
    V, e = basegraph(m, diag)

    def rank2(verts, edges):
        loc = {verts[0]: (0, 0)}
        adj = {v: [] for v in verts}
        for a, b, x, y in edges:
            adj[a].append((b, x, y))
            adj[b].append((a, -x, -y))
        stack = [verts[0]]
        direction = None
        two = False
        while stack:
            a = stack.pop()
            x, y = loc[a]
            for b, u, v in adj[a]:
                if b not in loc:
                    stack.append(b)
                    loc[b] = x + u, y + v
                else:
                    i, j = x + u - loc[b][0], y + v - loc[b][1]
                    if i or j:
                        if direction is None:
                            direction = i, j
                        elif i * direction[1] != j * direction[0]:
                            two = True
        return two and len(loc) == len(verts)

    result = {}
    for n in (8, 9):
        for vertices in combinations(V, n):
            S = set(vertices)
            edges = [(a, b, x, y) for a, b, x, y in e if a in S and b in S]
            if len(edges) < n + 1 or not rank2(vertices, edges):
                continue
            for j in range(n + 1, len(edges) + 1):
                for F0 in combinations(edges, j):
                    if rank2(vertices, F0):
                        result[n, j] = result.get((n, j), 0) + 1
    return {k: F(v, len(V)) for k, v in result.items()}


if __name__ == "__main__":
    for diag in (False, True):
        print("m=3, diagonal", diag, rank_count_3(diag), flush=True)
    for m in range(3, 7):
        for q in (F(1, 2), F(2, 3)):
            print(m, q, check_series(m, q), flush=True)
