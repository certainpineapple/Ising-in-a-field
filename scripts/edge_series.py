"""Threshold series by the deformed branch point, using the two-sided F.
All arithmetic is rational. Inner polynomials are in y = Y-3/5.
"""

from fractions import Fraction as F
from math import comb
from functools import lru_cache
from box_strips import cylinder
from layer_algebra import choose
from family_closed import numerators

K = 4
Y0 = F(3, 5)
ZERO = (F(0),) * (K + 1)
ONE = (F(1),) + ZERO[1:]


def scale(a, c):
    return tuple(x * c for x in a)


def add(*terms):
    return tuple(sum(x, F(0)) for x in zip(*terms)) if terms else ZERO


def mul(a, b):
    return tuple(
        sum((a[j] * b[h - j] for j in range(h + 1)), F(0)) for h in range(K + 1)
    )


@lru_cache(None)
def Ypow(i):
    return tuple(choose(i, k) * Y0 ** (i - k) for k in range(K + 1))


@lru_cache(None)
def Gpow(i):
    return tuple((-1) ** k * choose(i, k) * (1 - Y0) ** (i - k) for k in range(K + 1))


def xmul(A, B):
    return [add(*(mul(A[i], B[n - i]) for i in range(n + 1))) for n in range(K + 1)]


def xpow(A, q):
    if A[0] != ONE:
        raise ValueError("unit needed")
    out = [ONE]
    for n in range(1, K + 1):
        out.append(
            add(
                *(
                    scale(mul(A[k], out[n - k]), F((q + 1) * k - n, n))
                    for k in range(1, n + 1)
                )
            )
        )
    return out


def branch(L=5):
    """Return 4a/r(1,X)^2 through X^4 by the independent single-particle branch."""
    if L <= K:
        raise ValueError("length too short")
    N = L + K
    m = N // 2 + 1
    plane = cylinder(m, m, N)
    cols = []
    for h in range(-(K // 2), L + K // 2 + 1):
        a, b = sorted((abs(h), abs(L - h)), reverse=True)
        cols.append(cylinder(a, b, N))
    a = []
    for n in range(L, N + 1):
        pol = [sum(c[n][k] - plane[n][k] for c in cols) for k in range(2 * n + 1)]
        term = add(
            *(scale(Ypow(k - L), F(v * L, n * 2**L)) for k, v in enumerate(pol) if v)
        )
        a.append(mul(Gpow(-L), term))
    return xpow(a, F(-2, L))


@lru_cache(None)
def angular(j):
    data = numerators()[j]
    return tuple(
        mul(
            Gpow(-1),
            add(
                *(
                    scale(
                        Ypow(h - j - 2),
                        F(c * 2 ** int(e), data["denominator"] * 4 ** (3 * j + 1)),
                    )
                    for e, terms in row.items()
                    for h, c in enumerate(terms)
                    if c
                )
            ),
        )
        for row in data["rows"]
    )


@lru_cache(None)
def coeff(j, n):
    """[v^n] v^(1/2) F_j((1-v^2)/(4a),1)."""
    m = j // 4
    b = n + 2 * j
    if b < 0:
        return ZERO
    return add(
        *(
            scale(
                p,
                sum(
                    (-1) ** i * choose(r - m, i) * choose(6 * j + 2 + m - r, b - i)
                    for i in range(b + 1)
                ),
            )
            for r, p in enumerate(angular(j))
        )
    )


def transformed(B, tops=2):
    # (v/delta)^(n-1/2) = (1+(1-B)*(delta^(-2)-1))^(n/2-1/4)
    C = [ZERO] + [scale(v, -1) for v in B[1:]]
    powers = [[ONE] + [ZERO] * K]
    for i in range(K):
        powers.append(xmul(powers[-1], C))
    out = {}
    for j in range(K + 1):
        for h in range(-2 * j, tops + 1):
            terms = []
            for i in range(j + 1):
                for k in range(j - i + 1):
                    b = powers[k][j - i]
                    if not any(b):
                        continue
                    for l in range(k + 1):
                        n = h + 2 * l
                        a = (-1) ** (k - l) * comb(k, l) * choose(F(2 * n - 1, 4), k)
                        if a:
                            terms.append(scale(mul(b, coeff(i, n)), a))
            val = add(*terms)
            if h < 0 and any(val):
                raise ArithmeticError(("uncancelled pole", j, h, val))
            if h >= 0:
                out[j, h] = val
    return out


def conv(a, b):
    return [sum((a[k] * b[n - k] for k in range(n + 1)), F(0)) for n in range(K + 1)]


def implicit(A):
    """Solve sum_j X^j A_j(y(X))=0 near y=0."""
    if A[0][0] or not A[0][1]:
        raise ValueError("simple root at 0 required")
    z = [F(0)] * (K + 1)
    for n in range(1, K + 1):
        B = [[F(1)] + [F(0)] * K]
        for _ in range(n):
            B.append(conv(B[-1], z))
        c = sum(A[j][k] * B[k][n - j] for j in range(n + 1) for k in range(n + 1 - j))
        z[n] = -c / A[0][1]
    return z


def series(L=5):
    B = branch(L)
    Q = transformed(B, K)
    curve = implicit([Q[j, 0] for j in range(K + 1)])
    curve[0] = Y0
    shift = implicit([[Q[j, k][0] for k in range(K + 1)] for j in range(K + 1)])
    return B, Q, curve, shift


if __name__ == "__main__":
    b, q, c, d = series()
    print("4a/r^2 at Y=3/5", *(r[0] for r in b))
    print("threshold Y(X)", *c)
    print("delta at Y=3/5", *d)
    print("constant value at centered threshold", *(q[j, 0][0] for j in range(K + 1)))
    assert c[1] == F(-152, 375) and d[1] == F(-38, 45)
    assert branch(6) == b
    print("pole cancellations and independent lengths agree")
