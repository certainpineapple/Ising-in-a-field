"""All minimal spin amplitudes at a primitive root by segment products."""

from functools import lru_cache
from math import gcd
from spin_cost import cost, frequency
from spin_jet import resvec


def arrangements(q, l):
    """(h, number of h+1 parts) when the number of parts is l."""
    if not (1 <= l <= q - 2 and (q - l) % 2 == 0):
        raise ValueError((q, l))
    return divmod((q + l - 2) // 2, l)


def profile(parts):
    """0-based insertion rows and bond multiplicities on the whole strip."""
    edges = [1]
    rows = []
    for h in parts:
        assert h >= 1
        rows.append(len(edges) + h - 1)
        edges.extend(range(2, h + 1))
        edges.extend(range(h, 0, -1))
    return tuple(rows), tuple(edges)


def primitive(q, p, g, j=1):
    if (p - 1) % q or gcd(q, j) != 1:
        raise ValueError((q, p, j))
    r = pow(g, j * ((p - 1) // q), p)
    if pow(r, q, p) != 1 or any(pow(r, k, p) == 1 for k in range(1, q)):
        raise ValueError("root order")
    return r


def segment(h, u, v, r, p):
    """One insertion on (u,r,...,r,v), with 2h-1 interior spins."""

    def end(x):
        t = (x - r) * pow(x * r - 1, -1, p) % p
        f = x * (1 - r * r) ** 2 * pow(r * (1 - r * x) ** 2, -1, p) % p
        return t, pow(f, h, p)

    x, a = end(u)
    y, b = end(v)
    ah = pow(2, h, p) * pow(r * pow(1 - r * r, -1, p), h * (h + 1), p) % p
    return a * b * pow(1 - x * y, -1, p) * ah % p


def amplitude(q, l, r, p, loop=True):
    """Leading vacuum-to-full coefficient. Use loop=False for ordinary H."""
    h, z = arrangements(q, l)

    @lru_cache(None)
    def rec(m, k):
        if m == 0:
            return int(k == 0)
        a = 1 + (l - m) * (2 * h - 1) + 2 * (z - k)
        y = 0
        for x in (0, 1):
            if 0 <= k - x < m:
                b = q - a - (2 * (h + x) - 1)
                u = pow(r, a, p)
                v = pow(r, b, p)
                y += segment(h + x, u, v, r, p) * rec(m - 1, k - x)
        return y % p

    factor = pow((r - 1) * pow(2 * (r + 1), -1, p), l, p) if loop else 1
    return rec(l, z) * factor % p


def pairs(q, j):
    """Ordered optimal splits for 1<=j<=q-2."""
    if not 1 <= j <= q - 2:
        raise ValueError((q, j))
    n = frequency(q, j)
    if n is None:
        return
    for l in range(q % 2 or 2, min(2 * j, q - 1), 2):
        t = 2 * j - l
        if t <= q - 2 and cost(q, l) + cost(q, t) == n:
            yield l, t


def weight(q, j, r, p, loop=True):
    values = {}
    ans = 0
    for a, b in pairs(q, j):
        for x in (a, b):
            if x not in values:
                values[x] = amplitude(q, x, r, p, loop)
        ans += values[a] * values[b]
    return ans % p


def check_column(q, p, g, j=1, maxp=0):
    r = primitive(q, p, g, j)
    got = resvec(q, p=p, rho=r, maxp=maxp)
    for l, v in got.items():
        y = amplitude(q, l, r, p)
        assert y == v, (q, p, j, l, v, y)
    return len(got)


if __name__ == "__main__":
    total = 0
    for q in range(3, 15):
        p, g = (50051, 2) if q == 11 else (65521, 17)
        js = [j for j in range(1, q // 2 + 1) if gcd(q, j) == 1] if q <= 10 else [1]
        n = sum(check_column(q, p, g, j, 22 if q >= 13 else 0) for j in js)
        total += n
        print("columns", q, n, flush=True)
    assert total == 63
    print("total", total)
