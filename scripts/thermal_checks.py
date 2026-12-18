"""Block identities, thermal derivatives and mixed responses. Use Python 3.10+, mpmath and NumPy.
Integer and Fraction identities are exact. Cylinder results are numerical only.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod, asinh, log, pi
import mpmath as mp
import numpy as np
from complex_field_check import mul, total, norm2, acc

K_C = asinh(1) / 2


def spin_weight(spins, edges, g):
    # exp(K) and exp(g) are rational. No graph-independent factors suppressed.
    return prod(x ** (spins[i] * spins[j]) for i, j, x in edges) * prod(
        v ** spins[i] for i, v in g.items()
    )


def spin_examples():
    """Absolute field, endpoint ratios and the positive deletion expansion."""
    edges = [
        (i, j, F(4 + i + j, 3 + i + j))
        for i, j in [(0, 1), (1, 2), (0, 3), (3, 4), (1, 4), (2, 5), (4, 5)]
    ]
    # Enumerate empty/even/odd tags on selected edges once.
    coeff = defaultdict(F)
    for choice in product((0, 1, 2), repeat=len(edges)):
        odd = set()
        adj = defaultdict(set)
        a = F(1)
        for (i, j, t), u in zip(edges, choice):
            if not u:
                continue
            adj[i].add(j)
            adj[j].add(i)
            if u == 1:
                a *= (t**2 + t**-2) / 2 - 1
            else:
                odd.symmetric_difference_update({i, j})
                a *= (t**2 - t**-2) / 2
        if odd != {0, 5}:
            continue
        # Count only tags in the distinguished component. Others are resummed.
        C = {0}
        for _ in range(6):
            C.update(j for i in list(C) for j in adj[i])
        if set(adj) != C:
            continue
        assert 5 in C
        coeff[frozenset(C)] += a * 2 ** len(C)
    assert len(coeff) >= 3 and min(coeff.values()) > 0

    def evaluate(g):
        cells = defaultdict(F)
        for s in product((-1, 1), repeat=6):
            cells[s[0], s[5]] += spin_weight(s, edges, g)
        a, b, c, d = (cells[i, j] for i, j in [(1, 1), (1, -1), (-1, 1), (-1, -1)])
        conn = F(0)
        for C, coef in coeff.items():
            free = sorted(set(range(6)) - C)
            J = [e for e in edges if e[0] in free and e[1] in free]
            h = {i: g[i] for i in free}
            sub = sum(
                spin_weight(dict(zip(free, s)), J, h)
                for s in product((-1, 1), repeat=len(free))
            )
            conn += coef * sub**2
        assert conn == 2 * (a * d - b * c)
        return 2 * conn / (a + b + c + d) ** 2, conn / (2 * (a * d + b * c))

    cov0, q0 = evaluate(dict.fromkeys(range(6), F(1)))
    mag = {i: F(3 + i, 2 + i) for i in range(6)}
    ca, qa = evaluate(mag)
    count = 0
    for s in product((-1, 1), repeat=5):
        cov, q = evaluate({i: mag[i] ** sign for i, sign in enumerate((1,) + s)})
        assert ca <= cov <= cov0
        assert qa <= q <= q0
        count += 1
    return len(coeff), count


def complex_edges(salt=0):
    """Block reconstruction with complex couplings, including cut edges.

    Vertex 10 stays pinned. Vertices 7 and 9 are beyond the shell.
    A factor 1+c*spin is proportional to exp(atanh(c)*spin); we clear
    denominators. Only identities are checked here, not an asymptotic bound.
    """
    edges = [
        (0, 1),
        (1, 2),
        (0, 3),
        (3, 4),
        (1, 4),
        (2, 5),
        (4, 5),
        (5, 6),
        (6, 7),
        (3, 8),
        (8, 9),
        (2, 10),
        (5, 10),
    ]
    T = (0, 1)
    U = set(range(6))
    S = (6, 8)
    W = defaultdict(lambda: (0, 0))
    both = defaultdict(lambda: (0, 0))
    pinned = defaultdict(lambda: (0, 0))
    weights = Counter()
    M = 99991
    for bits in product((-1, 1), repeat=10):
        s = bits + ((-1) ** salt,)
        a, tau = tuple(s[i] for i in T), tuple(s[i] for i in S)
        d = 1
        ini = out = (1, 0)
        for j, (i, k) in enumerate(edges + [(i, None) for i in range(10)]):
            X = s[i] * (1 if k is None else s[k])
            d *= (23 + j + X) if k is not None else (4 + j + X * (-1) ** (j + salt))
            z = M + (1 + j % 2) * X, X * ((j + salt) % 5 - 2)
            if i in U or k in U:
                ini = mul(ini, z)
            else:
                out = mul(out, z)
        weights[tau, a] += d
        acc(both, (tau, a), mul((d, 0), ini))
        if a == (1, 1):
            acc(pinned, tau, mul((d, 0), out))
        acc(W, a, mul((d, 0), mul(ini, out)))
    assert norm2(total(pinned.values())) > 0 and norm2(total(W.values())) > 0
    for a in W:
        assert (
            total(
                mul(pinned[t], mul((F(1, weights[t, (1, 1)]), 0), both[t, a]))
                for t in pinned
            )
            == W[a]
        )
    return len(W), len(pinned)


@lru_cache(maxsize=None)
def torus_hist(n):
    """Independent enumeration of the ordinary torus energy."""
    if not 3 <= n <= 4:
        raise ValueError("enumerate 3x3 or 4x4 only")
    edges = [(i * n + j, i * n + (j + 1) % n) for i in range(n) for j in range(n)]
    edges += [(i * n + j, ((i + 1) % n) * n + j) for i in range(n) for j in range(n)]
    return Counter(
        sum(s[i] * s[j] for i, j in edges) for s in product((-1, 1), repeat=n * n)
    )


def enumerate_torus(n, K):
    weights = [(v, k * mp.exp(K * v)) for v, k in torus_hist(n).items()]
    z = sum(w for v, w in weights)
    E = sum(v * w for v, w in weights) / z
    return (
        mp.log(z) / (n * n),
        E / (n * n),
        (sum(v * v * w for v, w in weights) / z - E**2) / (n * n),
    )


def torus_p(n, K):
    """Kaufman four products. Keep the signed analytic zero mode."""
    mu = mp.log(mp.sinh(2 * K)) / 2
    b = mp.sqrt(2) * mp.sinh(mu)
    Z = 0
    for a in (mp.mpf(0), mp.mpf("0.5")):
        A, B = 1, 1
        for j in range(n):
            g = b if a == 0 and j == 0 else mp.sqrt(mp.sinpi((j + a) / n) ** 2 + b * b)
            t = n * mp.asinh(g)
            A *= 2 * mp.sinh(t)
            B *= 2 * mp.cosh(t)
        Z += A + B
    return mp.log(2) / 2 + mu + mp.log(Z / 2) / (n * n)


def torus_values(n, K):
    return tuple(mp.diff(lambda k: torus_p(n, k), K, m) for m in range(3))


def cylinder(n, K, H, tol=2e-11, iterations=400):
    """Infinite-length fixed-width strip, periodic width. Double precision.

    Propagate a row, its first K derivative, and its second derivative.
    The common exp(2*n*K+n*H) omitted from each transfer row is restored.
    """
    if n < 3 or n > 20:
        raise ValueError("width out of range")
    states = 1 << n
    labels = np.arange(states)
    down = np.array([i.bit_count() for i in range(states)], dtype=float)
    broken = down[labels ^ ((labels >> 1) | ((labels & 1) << (n - 1)))]
    d = -2 * broken
    diag = np.exp(d * K - 2 * H * down)
    q = np.exp(-2 * K)
    x = np.zeros((3, states))
    x[0, 0] = 1
    last = None
    for it in range(iterations):
        for j in range(n):
            t = x.reshape(3, -1, 2, 1 << j)
            u = q * t[:, :, ::-1, :]
            u[2] += 4 * (u[0] - u[1])
            u[1] -= 2 * u[0]
            t += u
        x[2] += d * (2 * x[1] + d * x[0])
        x[1] += d * x[0]
        x *= diag
        z, a, b = x.sum(axis=1)
        E = a / z
        V = b / z - E * E
        x /= z
        x[1] -= E * x[0]
        x[2] -= 2 * E * x[1] + (b / z) * x[0]
        now = np.array([2 * K + H + log(z) / n, 2 + E / n, V / n])
        if not np.isfinite(now).all():
            raise ArithmeticError(now)
        if it > 12 and np.max(np.abs(now - last)) < tol:
            return tuple(now), it + 1
        last = now
    raise ArithmeticError("iterations exhausted")


def mixed_cylinder(n, K, H, step=1 / 128):
    """H * d_H p_KK with K fixed. Also return the stencil correction.

    This checks a *finite circumference*. The correction is diagnostic only,
    not an interval bound on the error or on infinite-width extrapolation.
    """
    if not 0 < step < 0.5 or H <= 0:
        raise ValueError("use H>0 and 0<step<1/2")

    def delta(s):
        return (
            cylinder(n, K, H * (1 + s), tol=1e-12)[0][2]
            - cylinder(n, K, H * (1 - s), tol=1e-12)[0][2]
        ) / (2 * s)

    small, large = delta(step), delta(2 * step)
    corr = (small - large) / 3
    return small + corr, corr


if __name__ == "__main__":
    print("deletion sets and sign assignments", spin_examples())
    print("reconstruction", complex_edges(), complex_edges(1))
    with mp.workdps(35):
        kc = mp.asinh(1) / 2
        for n in (4, 8, 16, 32, 64, 128, 256):
            c = mp.diff(lambda k: torus_p(n, k), kc, 2)
            print("torus", n, mp.nstr(c, 12), mp.nstr(c - 8 / mp.pi * mp.log(n), 12))
    for H in (0.08, 0.04, 0.02, 0.01, 0.005):
        for n in (8, 12, 16):
            (p, e, c), steps = cylinder(n, K_C, H)
            print(
                f"field {H:.4g} n={n:2d} p={p:.10f} e={e:.10f} "
                f"heat={c:.9f} residual={c - 64 / (15 * pi) * log(1 / H):.8f} steps={steps}"
            )
    for H in (0.08, 0.04, 0.02, 0.01):
        for n in (8, 12, 16):
            mixed, corr = mixed_cylinder(n, K_C, H)
            print(
                f"mixed H={H:.4g} n={n:2d} H*dH_pKK={mixed:.8f} correction={corr:.2g}"
            )
