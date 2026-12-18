"""Explicit rational-coefficient all-real-field expansion at a frozen axis.

Inputs X=exp(-2|H|), Y=exp(-4Kx), Z=exp(-4Ky), all rational in (0,1).
Only the Python standard library is needed. No stored coefficients are read.
"""

from fractions import Fraction as F
from math import comb
from rod_spectrum import Strip
from intervals import ln_bounds, decimal


class Response:
    """Value, logarithmic X derivative, and second logarithmic X derivative."""

    __slots__ = ("a", "b", "c")

    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = F(a), F(b), F(c)

    def __add__(self, v):
        if isinstance(v, Response):
            return Response(self.a + v.a, self.b + v.b, self.c + v.c)
        return Response(self.a + v, self.b, self.c)

    __radd__ = __add__

    def __neg__(self):
        return Response(-self.a, -self.b, -self.c)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return (-self) + v

    def __mul__(self, v):
        if isinstance(v, Response):
            return Response(
                self.a * v.a,
                self.a * v.b + self.b * v.a,
                self.a * v.c + 2 * self.b * v.b + self.c * v.a,
            )
        return Response(self.a * v, self.b * v, self.c * v)

    __rmul__ = __mul__

    def __pow__(self, j):
        if j == 0:
            return Response(1)
        a, b, c = self.a, self.b, self.c
        if j == 1:
            return self
        return Response(
            a**j,
            j * a ** (j - 1) * b,
            j * a ** (j - 1) * c + j * (j - 1) * b * b * a ** (j - 2),
        )

    def __truediv__(self, v):
        if isinstance(v, Response):
            return self * (v ** (-1))
        return self * F(1, v)

    def __rtruediv__(self, v):
        return self ** (-1) * v


def rod_log(n, X, Z):
    """log J in powers of eta=Y/(1-Y) for a fixed physical X."""
    pows = [[1] + [0] * n] + [
        [(-1) ** i * comb(i + k - 1, i) for i in range(n + 1)] for k in range(1, n + 1)
    ]

    def log_lambda(m):
        w = Strip(m, n, X * Z, X)
        g = [0 * X]
        for j in range(n):
            w.update(j, pows, n)
            value = w.next_value(j + 1)
            g.append(
                value
                - sum(i * g[i] * w.lam[j + 1 - i] for i in range(1, j + 1)) / F(j + 1)
            )
        return g

    return [u - v for u, v in zip(log_lambda(n), log_lambda(n - 1))]


def transform(n, beta):
    """sinh^2(beta*atanh(sqrt(z))) through degree n."""
    beta = F(beta)
    # f(z)=exp(2 beta atanh(z)), (1-z^2)f'=2 beta f.
    f = [F(1), 2 * beta]
    for k in range(1, 2 * n):
        f.append((2 * beta * f[-1] + (k - 1) * f[-2]) / (k + 1))
    return [F(0)] + [f[2 * k] / 2 for k in range(1, n + 1)]


def compose(g, p):
    n = len(g) - 1
    powers = [F(1)] + [F(0)] * n
    out = [0 * g[0] for _ in g]
    for j in range(1, n + 1):
        powers = [F(0)] + [
            sum(powers[k - i] * p[i] for i in range(1, k + 1)) for k in range(1, n + 1)
        ]
        for k in range(j, n + 1):
            out[k] += g[j] * powers[k]
    return out


def disc_radius(X):
    """Conservative integer d so sin(pi/(4d)) < tanh |H|."""
    target = 11 * (1 + X) / (14 * (1 - X))
    d = int(target) + 1
    return d, F(14 * d - 11, 14 * d + 11)


def map_point(Y, d):
    """tanh^2(d atanh sqrt(Y)), exact for rational Y."""
    a = sum(comb(d, 2 * j) * Y**j for j in range(d // 2 + 1))
    b = sum(comb(d, 2 * j + 1) * Y**j for j in range((d + 1) // 2))
    return Y * (b / a) ** 2


def evaluate(X, Y, Z, n, bits=90):
    X, Y, Z = F(X), F(Y), F(Z)
    if not all(0 < u < 1 for u in (X, Y, Z)) or n < 1:
        raise ValueError("0<X,Y,Z<1 and order >=1")
    d, R = disc_radius(X)
    z = map_point(Y, d)
    g = compose(rod_log(n, Response(X, X, X), Z), transform(n, F(1, d)))
    val = sum(v * z**j for j, v in enumerate(g))
    tail = z ** (n + 1) / (1 - z)
    u = X / R
    ep, em, ec = u * tail, 2 * u * tail, 4 * u / (1 - u) * tail
    lo, hi = ln_bounds(X * X * Y * Z, bits)
    return (
        d,
        z,
        dict(
            p=(-hi / 4 + max(0, val.a - ep), -lo / 4 + min(X, val.a + ep)),
            M=(max((1 - X) / (1 + X), 1 - 2 * val.b - em), min(1, 1 - 2 * val.b + em)),
            chi=(max(0, 4 * val.c - ec), min((1 + X) / (1 - X), 4 * val.c + ec)),
        ),
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser()
    p.add_argument("--X", type=F, default=F(1, 16))
    p.add_argument("--Y", type=F, default=F(1, 16))
    p.add_argument("--Z", type=F)
    p.add_argument("--n", type=int, default=5)
    args = p.parse_args()
    d, z, result = evaluate(
        args.X, args.Y, args.Y if args.Z is None else args.Z, args.n
    )
    print("order", args.n, "d", d, "coordinate", z)
    for name, (a, b) in result.items():
        print(name, decimal(a, 14, False), decimal(b, 14, True))
