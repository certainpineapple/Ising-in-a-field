"""Integer series for finite graphs and momentum sectors for Ising transfer matrices."""

from fractions import Fraction as F
from functools import lru_cache
from math import log, pi
import numpy as np


def shift(x, width, by=1):
    by %= width
    return ((x << by) & ((1 << width) - 1)) | (x >> (width - by))


def log_coeff(c):
    u = [F(0)]
    assert c[0] == 1
    for j in range(1, len(c)):
        u.append(c[j] - sum((i * u[i] * c[j - i] for i in range(1, j)), F(0)) / j)
    return tuple(u)


@lru_cache(None)
def exact(n, h, q, order, kind, twist=0):
    """Per-site log of reduced polynomial. Edges with one exterior + end count."""
    assert isinstance(q, F) and 0 < q < 1
    assert kind in ("box", "tube", "torus", "diagonal")
    assert n >= 1 and h >= 1
    N = n * h
    edges = 2 * N + (n + h if kind == "box" else n if kind == "tube" else 0)
    a, b = q.numerator, q.denominator
    # With b**edges cleared, each coefficient is <= 2**N * b**edges.
    bits = N + (b**edges).bit_length() + 1
    block = 1 << bits
    mask = (1 << ((order + 1) * bits)) - 1

    def weight(d, count, bonds):
        return (a**d * b ** (bonds - d) << (bits * count)) & mask

    size = 1 << n
    states = range(size)
    ones = [s.bit_count() for s in states]

    def step(t, s):
        d = (t ^ s).bit_count()
        if kind == "diagonal":
            d += (t ^ shift(s, n)).bit_count()
        elif kind == "box":
            d += (s ^ (s << 1)).bit_count()
        else:
            d += (s ^ shift(s, n)).bit_count()
        return weight(d, ones[s], 2 * n + int(kind == "box"))

    T = [[step(t, s) for s in states] for t in states]
    TT = tuple(zip(*T))

    def propagate(t):
        vec = T[t]
        for _ in range(1, h):
            vec = [sum(x * y for x, y in zip(vec, col)) & mask for col in TT]
        return vec

    if kind in ("tube", "box"):
        Z = sum(v * weight(ones[t], 0, n) for t, v in enumerate(propagate(0))) & mask
    else:
        Z = sum(propagate(s)[shift(s, n, twist)] for s in states) & mask
    c = [F((Z >> (bits * j)) & (block - 1), b**edges) for j in range(order + 1)]
    return tuple(x / N for x in log_coeff(c))


def plane(order, q):
    # Rectangular second differences. Connected supports have w+h <= order+1.
    result = [F(0)] * (order + 1)
    for delta, sign in enumerate((1, -3, 3, -1)):
        total = order + 1 - delta
        for w in range(1, total // 2 + 1):
            h = total - w
            scale = sign * w * h * (1 if h == w else 2)
            for j, c in enumerate(exact(w, h, q, order, "box")):
                result[j] += scale * c
    return result


def series(n, q, order=None):
    order = 2 * n if order is None else order
    p = plane(order, q)
    a = exact(n, order + 1, q, order, "tube")
    b = exact(n, order, q, order, "tube")
    cyl = [(order + 1) * x - order * y for x, y in zip(a, b)]
    tor = exact(n, n, q, order, "torus")
    dbl = exact(n, 2 * n, q, order, "torus")
    diag = exact(n, 2 * n, q, order, "diagonal")
    return p, cyl, tor, dbl, diag


def orbits(n):
    ret = []
    visited = set()
    for s in range(1 << n):
        if s in visited:
            continue
        a = []
        while s not in visited:
            visited.add(s)
            a.append(s)
            s = shift(s, n)
        ret.append(a)
    return ret


def bands(n, K, H):
    """All translation blocks, with multiplicities and d log(lambda)/(n dH)."""
    orb = orbits(n)
    roots = np.asarray([a[0] for a in orb])
    periods = np.asarray([len(a) for a in orb])
    ones = np.asarray([s.bit_count() for s in range(1 << n)])
    walls = np.asarray([(x[0] ^ shift(x[0], n)).bit_count() for x in orb])
    diag = np.exp(-K * walls - H * ones[roots])
    # T is divided by exp(n(2K+H)).
    v = np.exp(-2 * K * ones)
    base = np.empty((n, len(orb), len(orb)), float)
    for j in range(n):
        rot = np.asarray([a[j % len(a)] for a in orb])
        base[j] = v[np.bitwise_xor.outer(roots, rot)]
    base = np.fft.fft(base, axis=0)
    factor = diag * np.sqrt(periods / n)
    vals = []
    for j in range(1 + n // 2):
        ok = np.nonzero((periods * j) % n == 0)[0]
        t = base[j][np.ix_(ok, ok)] * np.outer(factor[ok], factor[ok])
        assert np.max(np.abs(t - t.T.conj())) < 5e-13
        eig, u = np.linalg.eigh(t)
        mag = (1 - 2 * ones[roots[ok]] / n) @ (np.abs(u) ** 2)
        mult = 1 if 2 * j in (0, n) else 2
        vals.append((mult, eig[::-1], mag[::-1]))
    assert sum(w * len(e) for w, e, z in vals) == 1 << n
    return vals


def observe(n, K, H):
    vals = bands(n, K, H)
    lead = vals[0][1][0]
    p = 2 * K + H + log(lead) / n
    M = vals[0][2][0]

    def finite(m, twist):
        Z, dZ = 0.0, 0.0
        for j, (w, e, z) in enumerate(vals):
            mass = w * np.cos(2 * pi * j * twist / n) * (e / lead) ** m
            Z += mass.sum()
            dZ += mass @ z
        return p + log(Z) / (n * m), dZ / Z

    pt, mt = finite(n, 0)
    ps, ms = finite(n, n // 2)
    tau = log(lead / vals[0][1][1])
    gap = [tau] + [log(lead / e[0]) for w, e, z in vals[1:]]
    return dict(
        n=n,
        p=p,
        M=M,
        pt=pt,
        mt=mt,
        ps=ps,
        ms=ms,
        fixed=2 * p - pt,
        fixedM=2 * M - mt,
        shear=2 * ps - pt,
        shearM=2 * ms - mt,
        tau=tau,
        bands=gap,
    )


if __name__ == "__main__":

    for n in (3, 4):
        q = F(1, 2)
        p, c, t, r, d = series(n, q)
        i = 2 * n - 1
        print(
            "exact n",
            n,
            "axis",
            2 * c[i] - t[i] - p[i],
            "projection",
            (2 * r[i] + d[i] - t[i]) / 2 - p[i],
            flush=True,
        )
