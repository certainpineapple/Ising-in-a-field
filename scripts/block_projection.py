"""Local angle bounds. Last estimate depends on sine-Gordon field theory."""

from itertools import combinations
import mpmath as mp
import numpy as np

from shared_sign_codes import conditional_plasma


def local_gain(z, edges):
    """Return minus mean, variance, and logarithmic gain in one block."""
    kappa = sum(b * (w - z * z) for i, j, b, w in edges) / (1 + z) ** 2
    var = sum(
        b * b * ((z * z + w * w) / (1 + z) ** 2 - (z * z - w) ** 2 / (1 + z) ** 4)
        for i, j, b, w in edges
    )
    for (i, j, b, w), (k, l, c, u) in combinations(edges, 2):
        if {i, j} & {k, l}:
            var += 2 * b * c * z * (z + w) * (z + u) / (1 + z) ** 4
    return kappa, var, np.log1p(kappa * kappa / var) if kappa > 0 else 0.0


def single_bond(K, H):
    """Numerical quadrature of the zero-field integral."""
    with mp.workdps(40):
        v = mp.tanh(H)
        t = mp.tanh(K)
        k = 2 * mp.sinh(4 * K) / mp.cosh(4 * K) ** 2
        p = mp.log(2 * mp.cosh(4 * K)) + mp.quad(
            lambda u: mp.log((1 + mp.sqrt(1 - k * k * mp.sin(u) ** 2)) / 2),
            [0, mp.pi / 2, mp.pi],
        ) / (2 * mp.pi)
        baseline = (p + mp.log(2 * mp.cosh(2 * H))) / 2
        d = max(t - v * v, 0) ** 2 / ((1 + v * v) ** 2 * (1 + t * t))
        return baseline, baseline + mp.log1p(-d) / 4


def critical_gain(c, l, A):
    R = (A / c**2) ** 4
    if l < R:
        raise ValueError("the disk should fit in the displacement square")

    def moment(s):
        return (
            mp.pi * l * l * R ** (2 - s) / (2 - s)
            - 4 * l * R ** (3 - s) / (3 - s)
            + R ** (4 - s) / (4 - s)
        )

    J = A * A * moment(0.5) / (c * c) - 2 * A * moment(0.25) + c * c * moment(0)
    Q = A * moment(0.25) / (c * c) - moment(0)
    T = mp.pi * R * R / 7
    return mp.log1p(J * J / (J + 2 * c**3 * T * Q)) / l**2


if __name__ == "__main__":
    with mp.workdps(40):
        print("zero-field baseline and one-bond upper bound, K=H=log(2)/2")
        print([mp.nstr(y, 17) for y in single_bond(mp.log(2) / 2, mp.log(2) / 2)])
        A, _, _, pressure, old = conditional_plasma()
        c, l = mp.mpf("1.048"), mp.mpf("2.9")
        gain = critical_gain(c, l, A)
        conditional = 8 * (c + pressure * c ** (-mp.mpf(8) / 7) - gain) / 15
        print("gain independent of plasma formula:", mp.nstr(gain, 18))
        print(
            "conditional amplitude bounds:", mp.nstr(old, 18), mp.nstr(conditional, 18)
        )
