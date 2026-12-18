"""Separate the first branch on a displaced contour and test the first remainder.
Raw cylinder test uses length ell+1 only to determine the single branch, and
length ell to obtain the observed excess. All entries are rational.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, pi, sqrt
from period_inputs import ROOT, SHORT, read


def harmonic(m, j):
    """[eta^j] s^m outside both poles. Only j>=0 is requested."""
    return comb(m, (m - j) // 2) if 0 <= j <= m and (m - j) % 2 == 0 else 0


@lru_cache(None)
def shape(l, j=0):
    """Coefficients of gamma^k after factoring out a^ell. gamma=(1-Y)/Y."""
    if l < 1 or j < 0 or j > l or (j - l) % 2:
        raise ValueError("harmonic")
    out = [F(-comb(2 * l, l + j), 2)]
    # (s-1/s)^k (1+s*z+z^2)^l. Each negative power of s contributes zero.
    # Recurrence for the harmonic of s^r (s-s^(-1))^k, r may be negative.
    row = [harmonic(m, j) for m in range(-l, l + 1)]
    for k in range(1, l + 1):
        row = [row[i + 2] - row[i] for i in range(len(row) - 2)]
        v = 0
        for h in range((l - k) // 2 + 1):
            r = l - k - 2 * h
            v += comb(l, h) * comb(l - h, r) * row[l - k + r]
        out.append(v)
    return tuple(out)


def formula(l, j, Y):
    alpha = Y * (1 - Y)
    g = (1 - Y) / Y
    v = F(0)
    for c in reversed(shape(l, j)):
        v = v * g + c
    return v * alpha ** (2 * l)


def marked(table, n, Y):
    s = F(0)
    for c in reversed(table[n]):
        s = s * Y + c
    return s


def raw(l, j, Y, source=SHORT):
    if j < 0 or j > l or (l - j) % 2:
        raise ValueError("harmonic")
    a = read(source)
    L = l + 1
    alpha = Y * (1 - Y)
    if a["D"] < 2 * l + 1:
        raise ValueError("short series")
    plane = read(ROOT / "pressure46.json")["rows"]

    @lru_cache(None)
    def pp(n):
        return marked(plane, n, Y)

    def contrast(u, v, n):
        A, B = sorted((abs(u), abs(v)), reverse=True)
        if A > a["m"]:
            # Optional: the first nonzero term follows from the shortest paths.
            if n == A + B:
                return comb(n, A) * alpha**n
            raise ValueError(("width", A, B, n))
        return marked(a["coeff"][f"{A},{B}"], n, Y) - pp(n)

    obs = contrast((l + j) // 2, (l - j) // 2, 2 * l) / 2
    D = 2 * l - j
    # A_i(z)=[u^i] F_L/(alpha X eta)^L at eta=1/z, X=u*z.
    A = []
    for i in range(l + 1):
        line = [F(0)] * (D + 1)
        n = L + i
        for h in range(-(i // 2), L + i // 2 + 1):
            r = 2 * (L - h) + i
            if r <= D:
                line[r] += F(L, n) * contrast(L - h, h, n) / alpha**L
        A.append(line)
    assert A[0][0] == 1
    # B=A^(l/L). B0=(1+z^2)^l. Use A*dB=(l/L)*B*dA.
    power = F(l, L)
    B = [[F(comb(l, i // 2)) if i % 2 == 0 else F(0) for i in range(D + 1)]]
    for i in range(1, l + 1):
        u = [F(0)] * (D + 1)
        for h in range(1, i + 1):
            r = ((power + 1) * h - i) / i
            for x, v in enumerate(A[h]):
                if v:
                    for y, w in enumerate(B[i - h][: D - x + 1]):
                        if w:
                            u[x + y] += r * v * w
        for x in range(D + 1):
            u[x] -= sum(A[0][y] * u[x - y] for y in range(2, x + 1, 2))
        B.append(u)
    return obs - alpha**l * B[l][D]


def scaled(l, j, Y):
    """At zero activity divide the first remainder by the predicted Gaussian."""
    from math import exp

    return (
        float(formula(l, j, Y) / (2 * Y * (1 - Y)) ** (2 * l))
        * sqrt(pi * l)
        / 2
        * exp(j * j / l)
    )


if __name__ == "__main__":
    count = 0
    for l in range(1, 9):
        for j in range(l % 2, l + 1, 2):
            for Y in [F(1, 2), F(3, 5), F(2, 3), F(3, 4)]:
                val = raw(l, j, Y, SHORT)
                assert val == formula(l, j, Y), (l, j, Y, val, formula(l, j, Y))
                count += 1
    print("exact raw comparisons", count)
    for Y in (F(3, 5), F(2, 3), F(3, 4)):
        print(Y, *[round(scaled(l, 0, Y), 9) for l in (16, 64, 256, 512)])
