"""Rational bounds on B and r*dB/dr from fixed-direction rational functions."""

from fractions import Fraction as F
from rod_spectrum import solve
from rod_field import Response, compose, disc_radius, transform, map_point
from intervals import decimal


def bounds(n, r, Y, Z, x1, E, d=None):
    """Use the explicit sufficient condition T<1 from the resummation bound."""
    r, Y, Z, x1, E = map(F, (r, Y, Z, x1, E))
    if not (
        n >= 1
        and 0 < Y < 1
        and 0 < Z < 1
        and 0 < x1 < 1
        and 0 < r < 1
        and E > Y / (1 - Y)
    ):
        raise ValueError("parameters outside the domain")
    d0, _ = disc_radius(x1)
    if d is None:
        d = d0
    if not isinstance(d, int) or d < d0:
        raise ValueError("insufficient d")
    T = (1 + E) * (1 + x1) ** 2 * r / x1
    if T >= 1:
        raise ValueError("the simple sufficient test T<1 fails")
    return series_bounds(n, r, Y, Z, x1, E, d, T)


def series_bounds(n, r, Y, Z, x1, E, d, T):
    """Given a proven T upper bound below 1, apply the Taylor estimate."""
    z, zE = map_point(Y, d), map_point(E / (1 + E), d)
    rho = z / zE
    scale = (1 + x1) * (1 + E / 2) * T / (1 - T)
    error = scale * rho ** (n + 1) / (1 - rho)
    R = Response(r, r, r)
    f = solve(n, Z * R, R)
    eta = [v * ((1 - Z) * R) ** b for b, v in enumerate(f)]
    g = compose(eta, transform(n, F(1, d)))
    out = eta[0] + sum(v * z**i for i, v in enumerate(g))
    return (out.a - error, out.a + error), (out.b - error, out.b + error)


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--r", type=F, default=F(1, 128))
    p.add_argument("--Y", type=F, default=F(1, 64))
    p.add_argument("--Z", type=F, default=F(1, 64))
    p.add_argument("--x1", type=F, default=F(1, 10))
    p.add_argument("--E", type=F, default=F(3))
    p.add_argument("--n", type=int, default=5)
    a = p.parse_args()
    for name, (lo, hi) in zip(("B", "r*dB/dr"), bounds(a.n, a.r, a.Y, a.Z, a.x1, a.E)):
        print(name, decimal(lo, 14, False), decimal(hi, 14, True))
