"""Replica traces on finite cones and exact real-axis error intervals."""

from fractions import Fraction as F
import numpy as np
from corner_exterior import edge, raw


def graph(h, w, cut, l):
    # The seam crosses the vertical bonds over columns 0 <= x < cut.
    n = h * w * l
    links = [0] * n

    def idx(k, x, y):
        return (k * h + y) * w + x

    for k in range(l):
        for y in range(h):
            for x in range(w):
                i = idx(k, x, y)
                js = []
                if x + 1 < w:
                    js.append(idx(k, x + 1, y))
                if y + 1 < h:
                    shift = int(y == h // 2 - 1 and x < cut)
                    js.append(idx((k + shift) % l, x, y + 1))
                for j in js:
                    assert i != j and not (links[i] >> j & 1)
                    links[i] |= 1 << j
                    links[j] |= 1 << i
    return links


def by_spins(h, w, cut, l, q):
    links = graph(h, w, cut, l)
    n = len(links)
    hist = {}
    # Gray code, so a spin flip updates the perimeter in constant time.
    s = a = b = 0
    for i in range(1 << n):
        if i:
            bit = i & -i
            delta = 1 if not (s & bit) else -1
            a += delta
            b += delta * (4 - 2 * (s & links[bit.bit_length() - 1]).bit_count())
            s ^= bit
        hist[a, b] = hist.get((a, b), 0) + 1
    assert len(links) == n and sum(hist.values()) == 1 << n
    z = [F(0)] * (n + 1)
    for (u, v), c in hist.items():
        z[u] += c * q**v
    return z


def by_row(h, w, cut, q, r, x):
    W = np.array([[F(1), q], [F(0), r]], dtype=object)
    V = np.array([[F(1)]], dtype=object)
    for i in range(w):
        V = np.kron(V, W)
    D = [x ** a.bit_count() * q ** (a ^ (a << 1)).bit_count() for a in range(1 << w)]
    T = (V * np.array(D, dtype=object)) @ V.T
    P = np.linalg.matrix_power(T, h // 2)[:, 0].reshape(1 << cut, -1)
    return P @ P.T


def compare():
    q, r = F(3, 5), F(4, 5)
    tests = 0
    for w, h, cut, lmax in [
        (2, 2, 1, 4),
        (3, 2, 1, 3),
        (3, 2, 2, 2),
        (4, 4, 2, 1),
        (2, 4, 1, 2),
    ]:
        z1 = by_spins(h, w, cut, 1, q)
        zl = [F(1)]
        for l in range(1, lmax + 1):
            zl = np.convolve(zl, z1).tolist()
            v = by_spins(h, w, cut, l, q)
            assert v[:4] == zl[:4]
            if l > 1:
                assert v[4] < zl[4]
            for x in (F(1), F(1, 3), F(7, 5)):
                s = sum(c * x**i for i, c in enumerate(v))
                R = by_row(h, w, cut, q, r, x)
                assert np.trace(np.linalg.matrix_power(R, l)) == s
                if h == w and cut == h // 2:
                    A = np.array(edge(raw(h // 2, q, x), q, r), dtype=object)
                    assert np.trace(np.linalg.matrix_power(A, 4 * l)) == s
                tests += 1
    return tests


def compose(series, d):
    """P(X(z)) modulo z^len(series), using Horner and a geometric filter."""
    if not 0 < d <= F(1, 16):
        raise ValueError("d")
    b = 1 - d
    out = [F(0)] * len(series)
    for a in series[::-1]:
        cur = F(0)
        nxt = [F(a)]
        for x in out[:-1]:
            cur = b * cur + x
            nxt.append((1 - d / 2) * x + d * d * cur)
        out = nxt
    return out


def reference(q, n):
    import json
    from pathlib import Path

    data = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )
    return [0] + [
        sum(c * q ** (2 * i) for i, c in enumerate(row))
        for row in data["rows"][1 : n + 1]
    ]

def mapped(q, d, z, n):
    # A stored strong-field series is used only to give a reproducible example.


    a = reference(q, n)
    assert len(a) == n + 1 and a[0] == 0
    b = compose(a, d)
    p = compose([F(0)] + [a[j] / j for j in range(1, n + 1)], d)
    u = 1 - d
    c = u * (1 - d / 2) / (1 - d / 2 + d * d)
    g = [F(1)] + [u**j - c**j for j in range(1, n + 1)]
    for j in range(1, n + 1):
        assert abs(b[j]) <= 3 and abs(p[j]) * j <= 6
        assert j * p[j] == sum(g[i] * b[j - i] for i in range(j + 1))
    x = z * (1 - d / 2 + d * d / (1 - u * z))
    return (
        x,
        sum(k * z**i for i, k in enumerate(p)),
        1 - 2 * sum(k * z**i for i, k in enumerate(b)),
        6 * z ** (n + 1) / (1 - z),
    )


if __name__ == "__main__":
    print("finite trace comparisons", compare())
    # q=9/10, tanh(K)=1/19. delta=pi/6 permits a=1/4.
    x, p, m, r = mapped(F(9, 10), F(1, 16), F(2, 5), 46)
    assert x == F(39, 100)
    for name, v, e, lo, hi in [
        ("pressure shift", p, r / 47, 24972956217998521988, 24972956217998521997),
        ("magnetization", m, r, 51986859958015229212, 51986859958015229609),
    ]:
        scale = 10**20
        assert F(lo, scale) < v - e <= v + e < F(hi, scale)
        print(name, f"{lo}/10^20 .. {hi}/10^20")
