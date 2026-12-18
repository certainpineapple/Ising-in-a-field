"""All-temperature helical cylinder polynomials for the Ising pressure.
Compute j [X^j] (p(l,s)-2K-H) as a polynomial in Y with integer coefficients.
Each transfer uses an l-bit word and at most one retained bit.
"""

from argparse import ArgumentParser
from math import comb
from pathlib import Path
from time import perf_counter
import json
from cylinder_intervals import geometry, rotate


from fractions import Fraction as F
from functools import lru_cache
from cylinder_intervals import rows


def logcoeff(a):
    assert a[0] == 1
    p = [F(0)]
    for k in range(1, len(a)):
        p.append(a[k] - sum((j * p[j] * a[k - j] for j in range(1, k)), F(0)) / k)
    return p


@lru_cache(None)
def strip(l, s, Y, D):
    """Difference of two plus-ended helical strips. No torus approximation."""
    if not isinstance(Y, F) or not 0 < Y < 1 or type(D) is not int or D < 1:
        raise ValueError("require rational 0<Y<1 and positive order")
    g, L, S, c, d = geometry(l, s)
    h = (D - 1) * L + 1
    den = Y.denominator ** (2 * g)
    shift = (h + 1) * g + (den ** (h + 1)).bit_length() + 1
    mask = (1 << ((D + 1) * shift)) - 1
    digit = (1 << shift) - 1
    edge = [Y.numerator**k * Y.denominator ** (2 * g - k) for k in range(2 * g + 1)]
    gates = [(i, j, a * shift, edge[b]) for i, j, a, b in rows(l, s)]
    v = [0] * (1 << l)
    v[0] = 1
    for it in range(1, h + 2):
        w = [0] * (1 << l)
        for i, j, bits, weight in gates:
            if v[i]:
                w[j] += ((weight * v[i]) << bits) & mask
        v = w
        if it >= h:
            Z = sum(w)
            b = den**it
            C = logcoeff([F((Z >> (k * shift)) & digit, b) for k in range(D + 1)])
            if it == h:
                old = C
    return tuple((x - y) / g for x, y in zip(C, old))


def decode(n, base, d):
    """Balanced digits. Caller supplies a proven sufficient base."""
    result = []
    for _ in range(d + 1):
        n, v = divmod(n + base // 2, base)
        result.append(v - base // 2)
    if n:
        raise ArithmeticError("unconsumed high digits")
    return result


def steps(l, s, D):
    if type(D) is not int or D < 1:
        raise ValueError("positive activity degree required")
    g, L, S, c, d = geometry(l, s)
    h = (D - 1) * L + 1
    N = g * (h + 1)
    bits = comb(N, min(D, N // 2)).bit_length() + 1
    stride = (2 * D + 1) * bits
    trim = (1 << ((D + 1) * stride)) - 1
    pos1 = stride + bits
    b = 1 << g
    last = 1 << (l - g)
    mask = b - 1
    perm = [rotate(x, -c, g) * last for x in range(b)]
    # Blocks for the older g bits, rotated to align their sites with the new word.
    flip = [[(i, i + (1 << k)) for i in range(b) if not i & (1 << k)] for k in range(g)]

    def inner(r, prev):
        z = [prev[r + j] for j in perm]
        # S between 1 and L-1: second predecessor is a retained bit.
        other = rotate((r >> ((S - 1) * g)) & mask, d, g)
        for k, f in enumerate(flip):
            a = pos1 if not other & (1 << k) else stride
            for i, j in f:
                v, w = z[i], z[j]
                z[i] = v + w
                z[j] = (((v << bits) + w) << a) & trim
        return z

    def end(prev):
        # When S=0 the retained bit is the NEW first bit; when L=S=1
        # it is the OLD first bit. In both cases each pair is counted once.
        Z = [0] * b
        for first in (0, 1):
            if not S:
                z = [prev[j] for j in perm]
                order = range(g - 1, -1, -1)
            else:
                z = [prev[j] if i % 2 == first else 0 for i, j in enumerate(perm)]
                order = range(g)
            for k in order:
                for i, j in flip[k]:
                    v, w = z[i], z[j]
                    other = (i >> (k + 1)) & 1 if k + 1 < g else first
                    t = stride if other else pos1
                    z[i] = v + w
                    z[j] = (((v << bits) + w) << t) & trim
            if not S:
                for i in range(first, b, 2):
                    Z[i] = z[i]
            else:
                Z = [a + b0 for a, b0 in zip(Z, z)]
        return Z

    v = [0] * (1 << l)
    v[0] = 1
    totals = []
    for step in range(1, h + 2):
        if not S or S == L:
            v = end(v)
        else:
            v = [c0 for r in range(last) for c0 in inner(r, v)]
        if step >= h:
            totals.append(sum(v))
    B = 1 << bits

    def poly(z):
        mask = B - 1
        rowmask = (1 << stride) - 1
        out = []
        for i in range(D + 1):
            row = z & rowmask
            z >>= stride
            out.append([(row >> (bits * j)) & mask for j in range(2 * i + 1)])
            if row >> ((2 * i + 1) * bits):
                raise ArithmeticError("invalid Y-degree")
        return out

    return g, poly(totals[0]), poly(totals[1])


def horner(row, base):
    z = 0
    for t in reversed(row):
        z = z * base + t
    return z


def logmarked(V):
    # Valid in any characteristic-zero coefficient ring, with V[0]=1.
    assert V[0] == 1
    W = [0]
    for i in range(1, len(V)):
        W.append(i * V[i] - sum(W[j] * V[i - j] for j in range(1, i)))
    return W


def polybase(D):
    # |j p_j(Y)| <= 1 on [0,1] by Lee-Yang.
    return 1 << (6 * D + 4)


def cylinder(l, s, D):
    g, f0, f1 = steps(l, s, D)
    base = polybase(D)
    v0, v1 = [logmarked([horner(row, base) for row in f]) for f in (f0, f1)]
    polys = []
    for j, (a, b) in enumerate(zip(v0, v1)):
        z, r = divmod(b - a, g)
        if r:
            raise ArithmeticError("nonintegral marked coefficient")
        poly = decode(z, base, 2 * j)
        assert sum(poly) == (0 if j == 0 else (-1) ** (j + 1))
        assert not poly[0]
        polys.append(poly)
    return polys


def batch(m, D, path, verbose=False):
    if type(m) is not int or m < 1:
        raise ValueError("positive width required")
    out = {"m": m, "D": D, "coeff": {}}
    t = perf_counter()
    for l in range(1, m + 1):
        for s in range(l + 1):
            out["coeff"][f"{l},{s}"] = cylinder(l, s, D)
        if verbose:
            print("width", l, "elapsed", round(perf_counter() - t, 3), flush=True)
    Path(path).write_text(
        json.dumps(out, separators=(",", ":")) + "\n", encoding="utf8"
    )
    return out


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("D", type=int)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    batch(args.m, args.D, args.out, True)
