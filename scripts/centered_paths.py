"""Centered stationary columns and the two surviving end points.
All tuple coordinates are on the infinite line. No periodic images are used.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from local_layers import local


def shift(I, a):
    return tuple(i + a for i in I)


def parts(I, lo=0, hi=None):
    for d in range(lo, min(len(I), hi if hi is not None else len(I)) + 1):
        for J in combinations(I, d):
            yield J, tuple(i for i in I if i not in J)


def centered(y, p):
    """Return coefficients of X^(-|I|) K L_I in the L basis."""

    @lru_cache(None)
    def raw(I, b):
        if not I:
            return ({(): 1},) + ({},) * b
        if I[0]:
            return tuple(
                {shift(D, I[0]): v for D, v in row.items()}
                for row in raw(shift(I, -I[0]), b)
            )
        u = local(I, None, y, b, 2 * len(I) + 2 * b, p)
        return tuple(
            {
                tuple(h - b - 1 for h in range(m.bit_length()) if m >> h & 1): v
                for m, v in a.items()
            }
            for a in u
        )

    @lru_cache(None)
    def moment(I, b):
        # E K m_I = E m_I, with the forced X powers removed.
        if not I:
            return int(b == 0)
        if I[0]:
            return moment(shift(I, -I[0]), b)
        return (
            sum(
                v * moment(D, b - q - len(D))
                for q, row in enumerate(raw(I, b))
                for D, v in row.items()
                if q + len(D) <= b
            )
            % p
        )

    @lru_cache(None)
    def inverse(I, b):
        if not I:
            return int(b == 0)
        if I[0]:
            return inverse(shift(I, -I[0]), b)
        return (
            -sum(
                moment(J, q) * inverse(Z, b - q)
                for J, Z in parts(I, 1)
                for q in range(b + 1)
            )
            % p
        )

    @lru_cache(None)
    def col(I, b):
        if not I:
            return {(): 1} if not b else {}
        if I[0]:
            return {shift(A, I[0]): v for A, v in col(shift(I, -I[0]), b).items()}
        mid = [defaultdict(int) for _ in range(b + 1)]
        for J, Z in parts(I):
            for c, row in enumerate(raw(J, b)):
                for k in range(b + 1 - c):
                    a = inverse(Z, k)
                    if a:
                        for D, v in row.items():
                            mid[c + k][D] += a * v
        out = defaultdict(int)
        for q, row in enumerate(mid):
            for D, v in row.items():
                v %= p
                if not v:
                    continue
                for T, A in parts(D, 0, b - q):
                    out[A] += v * moment(T, b - q - len(T))
        assert out[()] % p == 0
        return {A: v % p for A, v in out.items() if v % p}

    return col


def paths(J, y, p, extra=1):
    """All Schur paths through surplus J. Index h=0 means singleton.
    (grade, steps, input separation, output separation, angular exponent).
    The last extra columns are used to read and test the free translations.
    """
    col = centered(y, p)
    rows = defaultdict(int)
    for h in range(J + 2 + extra):

        def walk(I, q, l, w):
            for b in range(J - q + 1):
                for A, v in col(I, b).items():
                    c = w * v % p
                    if len(A) <= 2:
                        k = A[-1] - A[0]
                        e = A[0] + A[-1] - h - l - 1
                        rows[q + b, l + 1, h, k, e] -= c
                    elif q + b + len(A) - 2 <= J:
                        walk(A, q + b + len(A) - 2, l + 1, c)

        walk((0, h) if h else (0,), 0, 0, 1)
    return {k: v % p for k, v in rows.items() if v % p}


def split(rows, J, u, p):
    """Return free translations as symmetric Laurent coefficients, plus V."""
    A = defaultdict(int)
    for (q, l, h, k, e), v in rows.items():
        A[q, l, h, k] += v * pow(u, e, p)
    A = {k: v % p for k, v in A.items() if v % p}
    L = defaultdict(int)
    far = J + 2
    for (q, l, h, k), v in A.items():
        if h == far:
            assert k and abs(k - h) <= q + 1
            L[q, l, k - h] = v
    for (q, l, d), v in list(L.items()):
        assert L[q, l, -d] == v
    V = defaultdict(int, A)
    high = max(h for q, l, h, k in A)
    for (q, l, d), v in L.items():
        for h in range(1, high + 1):
            if h + d:
                V[q, l, h, abs(h + d)] -= v * (1 if h + d > 0 else -1)
    V[0, 0, 0, 0] = -1
    V[1, 0, 0, 0] = 1
    V = {k: v % p for k, v in V.items() if v % p and k[0] <= J}
    for q, l, h, k in V:
        assert h <= q + 1 and abs(h - k) <= q + l, (q, l, h, k)
    return dict(L), V
