"""Small and medium orders: pack the isotropic perimeter and area into integers.

This reference bit-parallel implementation uses the narrow side of a box.
The asymptotic sparse cut bound uses a separate algorithm.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb


def rectangles(w, n):
    """All needed heights for one width, sharing the transfer sweeps."""
    area = w * (n - w)
    digit = area + 1
    stride = (area + 1) * digit
    keep = (1 << ((n + 1) * stride)) - 1
    mask = (1 << digit) - 1
    labels = range(1 << w)
    shift = [
        x.bit_count() * digit + (x & ~(x << 1)).bit_count() * stride for x in labels
    ]
    v = [0] * (1 << w)
    v[0] = 1
    for h in range(1, n - w + 1):
        # The new row pays one vertical run for each old 0 -> new 1.
        for i in range(w):
            step = 1 << i
            for base in range(0, len(v), 2 * step):
                for j in range(base, base + step):
                    a, b = v[j], v[j + step]
                    v[j], v[j + step] = a + b, ((a << stride) + b) & keep
        for x in labels:
            v[x] = (v[x] << shift[x]) & keep
        if h >= w and n - h - w <= 3:
            t = sum(v)
            table = {}
            for d in range(2, n + 1):
                row = t >> (d * stride)
                for a in range((d + 1) // 2, min(w * h, d * d // 4) + 1):
                    c = (row >> (a * digit)) & mask
                    if c:
                        table[a, d] = c
            yield h, table


def log_derivative(tab, n):
    """Return coefficients of X*d_X log(P), without its zero constant."""
    bydeg = [[] for _ in range(n + 1)]
    work = [[0] * (d * d // 4 + 1) for d in range(n + 1)]
    for (a, d), c in tab.items():
        bydeg[d].append((a, c))
        work[d][a] = a * c
    for d in range(2, n + 1):
        for a, v in enumerate(work[d]):
            if not v:
                continue
            yield a, d, v
            for e in range(2, n - d + 1):
                r = work[d + e]
                for b, u in bydeg[e]:
                    r[a + b] -= u * v


@lru_cache(None)
def polynomials(n):
    out = {}
    for w in range(1, n // 2 + 1):
        for h, tab in rectangles(w, n):
            j = n - h - w
            mult = (-1) ** j * comb(3, j) * (1 if w == h else 2)
            for a, d, v in log_derivative(tab, n):
                out[a, d] = out.get((a, d), 0) + mult * v
    return {(a, d): F(c, a) for (a, d), c in out.items() if c}


if __name__ == "__main__":
    import sys
    from time import perf_counter

    for n in map(int, sys.argv[1:]):
        t = perf_counter()
        print(n, len(polynomials(n)), perf_counter() - t, flush=True)
