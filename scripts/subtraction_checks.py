"""Exact finite tests of the quadratic subtraction and buffered regrouping."""

from fractions import Fraction
from functools import cache
from math import factorial, prod
import sympy as sp


def matching_coefficients():
    x, y = sp.symbols("x y")
    v = (2, -3)
    c = ((3, -2), (-2, 5))
    # Two physical labels. Each may occur repeatedly in one monomial.
    g = 2 * x - 3 * y - (3 * x * x - 4 * x * y + 5 * y * y) / 2
    poly = sp.Poly(sum(g**i / factorial(i) for i in range(9)), x, y)

    @cache
    def pair(word):
        if not word:
            return 1
        a = word[0]
        return v[a] * pair(word[1:]) - sum(
            c[a][word[j]] * pair(word[1:j] + word[j + 1 :]) for j in range(1, len(word))
        )

    for i in range(9):
        for j in range(9 - i):
            assert poly.nth(i, j) * factorial(i) * factorial(j) == pair(
                (0,) * i + (1,) * j
            )


def buffered():
    # A one-dimensional ring tests only the conditional identity.
    # Use rational weights, also on bonds crossing block boundaries.
    n = 9
    full = (1 << n) - 1

    def grow(T):
        return (T | (T >> 1) | (T << 1) | (T >> (n - 1)) | (T << (n - 1))) & full

    def components(T):
        while T:
            A = T & -T
            while (B := T & grow(grow(grow(A)))) != A:
                A = B
            yield A
            T ^= A

    def values(s):
        return tuple(2 * ((s >> j) & 1) - 1 for j in range(n))

    spins = [values(s) for s in range(1 << n)]
    weights = [
        prod(
            (2 if row[j] * row[j - 1] == 1 else 1) * (3 if row[j] > 0 else 1)
            for j in range(n)
        )
        for row in spins
    ]

    def numerator(s, T):
        row = spins[s]
        # Activity at each occupied site is (1+sigma_i+2*sigma_i*sigma_{i+1})/8.
        return prod(
            1 + row[j] + 2 * row[j] * row[(j + 1) % n] for j in range(n) if T >> j & 1
        )

    @cache
    def conditional(A):
        outside = full ^ grow(A)
        d = {}
        for s, w in enumerate(weights):
            b = s & outside
            a, t = d.get(b, (0, 0))
            d[b] = a + w * numerator(s, A), t + w
        return {b: Fraction(a, t) for b, (a, t) in d.items()}

    ct = 0
    for T in range(1 << n):
        parts = list(components(T))
        if len(parts) < 2:
            continue
        ct += 1
        raw = sum(w * numerator(s, T) for s, w in enumerate(weights))
        rebuilt = sum(
            w * prod(conditional(A)[s & (full ^ grow(A))] for A in parts)
            for s, w in enumerate(weights)
        )
        assert raw == rebuilt
    assert ct > 0
    return ct


if __name__ == "__main__":
    matching_coefficients()
    print("paired coefficients through total degree eight:", 45)
    print("disconnected supports on a nine-site ring:", buffered())
    B = Fraction(17, 16)
    assert 2 * B**16 / 255 < Fraction(1, 33)
    assert (1 + Fraction(1, 33)) / (1 - Fraction(1, 33)) == B
