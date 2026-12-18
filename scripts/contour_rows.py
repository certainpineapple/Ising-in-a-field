"""Separate horizontal and vertical runs in the finite-lattice expansion."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb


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
