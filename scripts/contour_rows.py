"""Separate horizontal and vertical runs in the finite-lattice expansion."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from rational_functions import log_interval, rational_root
from strip_bounds import decimal_end


@lru_cache(None)
def counts(w, h, n):
    """(area, #horizontal runs, #vertical runs) for a plus-boundary box."""
    if w > h:
        return {(a, s, r): c for (a, r, s), c in counts(h, w, n).items()}
    rows = [(x, x.bit_count(), (x & ~(x << 1)).bit_count()) for x in range(1 << w)]
    state = {(0, 0, 0, 0): 1}
    for _ in range(h):
        nxt = defaultdict(int)
        for (last, a, r, s), c in state.items():
            for x, b, i in rows:
                j = (x & ~last).bit_count()
                if r + s + i + j <= n:
                    nxt[x, a + b, r + i, s + j] += c
        state = nxt
    out = defaultdict(int)
    for (_, a, r, s), c in state.items():
        out[a, r, s] += c
    return dict(out)


def connected(table, n):
    """a*[A^a X^r Y^s] log Z, by Z*(A d_A log Z)=A d_A Z."""
    bydeg = [[] for _ in range(n + 1)]
    for (a, r, s), c in table.items():
        if a:
            bydeg[r + s].append((a, r, s, c))
    work = [defaultdict(int) for _ in range(n + 1)]
    out = {}
    for k in range(2, n + 1):
        for a, r, s, c in bydeg[k]:
            work[k][a, r, s] += a * c
        for (a, r, s), value in work[k].items():
            if not value:
                continue
            out[a, r, s] = value
            for i in range(2, n + 1 - k):
                for b, x, y, c in bydeg[i]:
                    work[k + i][a + b, r + x, s + y] -= c * value
    return out


@lru_cache(None)
def plane(n):
    """Thermodynamic a*log coefficients through half-perimeter n."""
    out = defaultdict(int)
    for j in range(4):
        p = n - j
        for w in range(1, p // 2 + 1):
            h = p - w
            for (a, r, s), value in connected(counts(w, h, n), n).items():
                c = (-1) ** j * comb(3, j) * value
                out[a, r, s] += c
                if h != w:
                    out[a, s, r] += c
    return {k: v for k, v in out.items() if v}


def power(lam, positive, negative, n):
    """Series (lam+t)^positive / (1+lam*t)^negative through n."""
    # Multiply the logarithmic derivative by both linear factors.
    c = [lam**positive]
    for k in range(n):
        x = (positive - negative * lam * lam - (1 + lam * lam) * k) * c[-1]
        if k:
            x += lam * (positive - negative - k + 1) * c[-2]
        c.append(x / ((k + 1) * lam))
    return c


def coefficients(lam, n):
    """Isotropic balanced split, evaluated with exact rational lambda."""
    lam = F(lam)
    if not (0 < lam < 1 and n > 0):
        raise ValueError("require 0<lambda<1 and positive order")
    out = [[F(0), F(0)] for _ in range(n + 1)]
    for k in range(1, n + 1):
        out[k][0] = 2 * (-1) ** (k + 1) * lam**k / k
    reduced = defaultdict(int)
    for (a, r, s), c in plane(n).items():
        reduced[a, r + s] += c
    for (a, d), c in reduced.items():
        # Two directions together give (1-lam)^(2d) t^d times
        # (lam+t)^(2a-d) / (1+lam*t)^(2a+d).
        base = (1 - lam) ** (2 * d) * c
        for j, v in enumerate(power(lam, 2 * a - d, 2 * a + d, n - d)):
            out[j + d][0] += base * v / a
            out[j + d][1] -= 2 * base * v
    return out


def enclosure(q, z, n):
    from markov_rows import parameters

    q, z = F(q), F(z)
    R, lam = parameters(q, rational_root(z), rational_root)
    coeff = coefficients(lam, n)
    a, b = log_interval(1 / (q * q * z * (1 + lam * R) ** 4))
    p = sum(t[0] * R**k for k, t in enumerate(coeff))
    m = 1 + sum(t[1] * R**k for k, t in enumerate(coeff))
    tail = 2 * R ** (n + 1) / (1 - R)
    return (a / 2 + p - tail / (n + 1), b / 2 + p + tail / (n + 1)), (
        m - tail,
        m + tail,
    )


if __name__ == "__main__":
    for q, z, n in ((F(9, 16), F(1, 16), 10), (F(4, 21), F(1, 16), 10)):
        print("q,z,n,terms", q, z, n, len(plane(n)))
        for key, (lo, hi) in zip(("p", "M"), enclosure(q, z, n)):
            print(key, decimal_end(lo, False, 24), decimal_end(hi, True, 24))
