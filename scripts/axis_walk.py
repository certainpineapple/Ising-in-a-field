"""Leading poles by particle moves on one line, modulo a prime."""

from math import gcd, lcm
from itertools import combinations
from collections import defaultdict
from axis_poles import reconstruct, value


def initial(k, l, X, Z, p):
    """Projection from the vacuum to k points in l intervals, gaps single."""

    def div(a, b):
        return a * pow(b, -1, p) % p

    def W(h):
        return div(1 - Z, (1 - h) * (1 - Z * pow(h, -1, p)))

    def G(h):
        C = div(X * (1 - Z) ** 2 * (1 - X * X), (1 - X * Z) * (Z - X))
        u = pow(h, -1, p)
        return div(C, (1 - h) * (1 - u) * (1 - X * h) * (1 - X * u))

    out = {}
    for g in combinations(range(1, k), l - 1):
        h = X * Z % p
        points = [0]
        v = 1
        for i in range(1, k):
            if i in g:
                v = v * G(h) % p
                h = h * Z % p
                points.append(points[-1] + 2)
            else:
                v = v * W(h) % p
                points.append(points[-1] + 1)
            h = h * X % p
        if h != 1:
            raise ArithmeticError("not a resonance")
        out[tuple(points)] = v
    return out


def L(t, p):
    return t * pow(1 - t, -1, p) % p


def local(k, l, X, Z, p):
    v0, v1, v2 = L(X * Z, p), L(X, p), L(X * pow(Z, -1, p), p)
    a, c = (v1 - v0) % p, (v2 - v1) % p
    D = (-k * (1 + 2 * v0) - (k - 2 * l) * (a + c)) % p
    return D, a, c


def apply(v, entries, p):
    D, a, c = entries
    out = defaultdict(int)
    for points, w in v.items():
        if not w:
            continue
        S = set(points)
        single = sum(x - 1 not in S and x + 1 not in S for x in points)
        gaps = sum(x + 2 in S and x + 1 not in S for x in points)
        out[points] += w * (D + (single - gaps) * (a - c))
        for x in points:
            for d in (-1, 1):
                if x + d in S:
                    continue
                if (x - d in S) != (x + 2 * d in S):
                    continue
                T = S - {x} | {x + d}
                u = min(T)
                y = tuple(sorted(t - u for t in T))
                out[y] += w * (c if x - d in S else a)
    return {i: w % p for i, w in out.items() if w % p}


def projections(n, k, l, X, Z, p):
    if k < 2 or (k, l) == (2, 1):
        raise ValueError("vacuum mixing at lower order")
    start = k + 2 * l - 2
    v = u = initial(k, l, X, Z, p)
    entries = local(k, l, X, Z, p)
    for b in range(start, n + 1):
        yield b, sum(w * v.get(i, 0) for i, w in u.items()) % p
        v = apply(v, entries, p)


def residue(frac, Z, l, e, p):
    """(1-X^k Z^l)^e f where X^k Z^l=1 at this point."""
    num, den = frac
    # Expand den(Z+t) through t^e.
    c = [0] * (e + 1)
    for x in reversed(den):
        c = [(c[0] * Z + x) % p] + [(c[j] * Z + c[j - 1]) % p for j in range(1, e + 1)]
    if any(c[:e]) or not c[e]:
        raise ArithmeticError("multiplicity")
    return value(num, Z, p) * pow(-l, e, p) * pow(pow(Z, e, p) * c[e], -1, p) % p


def test(n, p=65521, g=17, report=False):
    M = lcm(*range(1, (n + 2) // 3 + 1))
    if (p - 1) % M:
        raise ValueError("field must contain the required roots")
    X = pow(g, M, p)
    sol = reconstruct(n, X, p)
    cnt = 0
    for k in range(2, n + 1):
        for l in range(1, min(k, (n - k + 2) // 2) + 1):
            if (k, l) == (2, 1):
                continue
            for j in range(l):
                if gcd(j, gcd(k, l)) > 1:
                    continue
                Z = pow(g, j * ((p - 1) // l) - k * (M // l), p)
                for b, h in projections(n, k, l, X, Z, p):
                    a = residue(sol[b], Z, l, b - k - 2 * l + 3, p)
                    if a != h:
                        raise ArithmeticError((b, k, l, j, a, h))
                    cnt += 1
                if report:
                    print(
                        "k l phase", k, l, j, "checked", n - k - 2 * l + 3, flush=True
                    )
    return cnt


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=9)
    args = ap.parse_args()
    print("checked", test(args.n, report=True))
