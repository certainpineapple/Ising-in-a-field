"""Exact susceptibility in t=tanh(K) from the inverse pressure equation.
OEIS A002906 comparison uses only a hash of the public 0..26 terms.
"""

from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pressure_inverse import load_table


def chi_series(B):
    n = len(B) - 1
    one = [1] + [0] * n
    t = [0, 1] + [0] * (n - 1)

    def plus(a, b, k=1):
        return [x + k * y for x, y in zip(a, b)]

    def mul(a, b):
        z = [0] * (n + 1)
        for i, c in enumerate(a):
            if c:
                for j, d in enumerate(b[: n + 1 - i]):
                    z[i + j] += c * d
        return z

    def inv(a):
        if a[0] != 1:
            raise ValueError("expected constant 1")
        r = [1]
        for k in range(1, n + 1):
            r.append(-sum(a[j] * r[k - j] for j in range(1, k + 1)))
        return r

    def square(a):
        return mul(a, a)

    u = square(t)
    plus2 = plus(one, u)
    w = mul(mul(u, square(plus(one, u, -1))), square(square(inv(plus2))))
    # w=t^2 (1-t^2)^2/(1+t^2)^4. Expand the exponential using f'=g'f.
    log = one.copy()
    log[0] = 0
    power = one
    for j in range(1, n // 2 + 1):
        power = mul(power, w)
        log = plus(log, power, -F(comb(2 * j, j) ** 2, 4 * j))
    exp = [1]
    for k in range(1, n + 1):
        z = F(sum(j * log[j] * exp[k - j] for j in range(1, k + 1)), k)
        if z.denominator != 1:
            raise ArithmeticError("non-integral zero-field series")
        exp.append(int(z))
    minus1 = plus(one, t, -1)
    plus1 = plus(one, t)
    I = mul(mul(plus2, square(inv(plus1))), exp)
    S = mul(t, square(mul(minus1, inv(mul(square(plus1), I)))))
    v = [4 * j for j in range(n + 1)]
    denominator = one
    power = one
    for j, b in enumerate(B[1:], 1):
        power = mul(power, S)
        h = [0] * (n + 1)
        for k in reversed(b[: n - j + 1]):
            h = mul(h, v)
            h[0] += k
        denominator = plus(denominator, mul(power, h), -(2 * j - 1))
    return inv(mul(I, denominator))


def checksum(c):
    return sha256(",".join(str(x) for x in c).encode("ascii")).hexdigest()


public_0_26 = "cba22ddfde9380581bc1999cd04f982d667c6300fac5a5bdd91614952f2ae914"


if __name__ == "__main__":
    z = chi_series(load_table())
    print("series through", len(z) - 1, "first", z[:6], "last", z[-1])
    if checksum(z[:27]) != public_0_26:
        raise ArithmeticError("A002906 digest mismatch")
    print("A002906 matched 0..26, SHA-256 for entire calculation", checksum(z))
    for n in [26, len(z) - 1]:
        print(
            "sum through",
            n,
            "at 1/19",
            sum(x * F(1, 19) ** i for i, x in enumerate(z[: n + 1])),
        )
