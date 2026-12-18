"""Finite minors of the infinite-plane zero-field Kac--Ward kernel.

Uses a midpoint Fourier grid, so all reported values are numerical checks.
The square specifies the local field support on the plane.
"""

import math
from itertools import combinations

import numpy as np


DIR = ((1, 0), (0, 1), (-1, 0), (0, -1))
TC = math.sqrt(2) - 1


def turns():
    angle = np.exp(1j * math.pi / 4)
    phase = [1, angle, 0, angle.conjugate()]
    return np.array([[phase[(j - i) % 4] for j in range(4)] for i in range(4)])


def signs_grid(t, p):
    px, py = np.broadcast_arrays(p[:, None], p[None, :])
    shift = np.exp(1j * np.stack([px, py, -px, -py], axis=-1))
    return np.eye(4) - t * shift[:, :, :, None] * turns()


class Kernel:
    def __init__(self, t, size=96):
        if not (0 < t < 1 and size >= 4):
            raise ValueError("use 0<t<1, size>=4")
        p = (np.arange(size) + 0.5) * (2 * math.pi / size)
        d = signs_grid(t, p)
        u = (np.eye(4) - (1 - t * t) * np.linalg.inv(d)) / t
        self.ft = np.fft.ifft2(u, axes=(0, 1))
        self.size = size

    def at(self, e, f):
        x, y, i = e
        u, v, j = f
        m = self.size
        return self.ft[(x - u) % m, (y - v) % m, i, j] * np.exp(
            1j * math.pi * ((x - u) + (y - v)) / m
        )

    def matrix(self, edges):
        states = []
        used = set()
        for (x, y), (u, v) in edges:
            i = DIR.index((u - x, v - y))
            if (x, y, i) in used:
                raise ValueError("edge occurs twice")
            pair = [(x, y, i), (u, v, (i + 2) % 4)]
            states.extend(pair)
            used.update(pair)
        return np.array(
            [[self.at(e, f) for f in states] for e in states], dtype=complex
        ).reshape(len(states), len(states))

    def corr(self, edges):
        return positive_root(self.matrix(edges))


def positive_root(a):
    if not a.size:
        return 1.0
    z = np.linalg.det(a)
    if abs(z.imag) > 2e-8 or z.real < -2e-8:
        raise ArithmeticError("minor is far from nonnegative, refine the Fourier mesh")
    return math.sqrt(max(0, z.real))


def serpentine(r):
    return [
        (x if not (y + r) % 2 else -x, y)
        for y in range(-r, r + 1)
        for x in range(-r, r + 1)
    ]


def form_factors(kernel, r, order=None):
    """Sum C_S over sets of even size j, split on whether 0 belongs to S."""
    points = serpentine(r)
    center = points.index((0, 0))
    n = len(points)
    last = n if order is None else min(order + 1, n)
    a = kernel.matrix(zip(points, points[1:]))
    bins = np.zeros((n + 1, 2))
    for k in range(0, last + 1, 2):
        for s in combinations(range(n), k):
            # Pair the endpoints consecutively on the path. Both orientations
            # of each selected edge enter the same principal submatrix.
            rows = [i for x, y in zip(s[::2], s[1::2]) for i in range(2 * x, 2 * y)]
            bins[k, int(center in s)] += positive_root(a[np.ix_(rows, rows)])
    return bins


def local_mag(bins, field, order=None):
    if field < 0:
        return -local_mag(bins, -field, order)
    w = math.tanh(field)
    last = len(bins) - 1 if order is None else order
    z = y = 0.0
    for k, (off, on) in enumerate(bins):
        if k <= last:
            z += (off + on) * w**k
        if k + 1 <= last:
            y += off * w ** (k + 1)
        if k and k - 1 <= last:
            y += on * w ** (k - 1)
    return y / z


def run_kernel(n, w):
    """Principal determinant on P equals w**(number of path sources)."""
    return w * w * np.triu(np.ones((n, n))) + (w * w - 1) * np.eye(n, k=-1)


if __name__ == "__main__":
    for t in (1 / 3, TC, 3 / 5):
        print("t =", t)
        for mesh in (48, 96, 192):
            k = Kernel(t, mesh)
            x, y, o = (1, 0), (0, 1), (0, 0)
            c1 = k.corr([(o, x)])
            c2 = k.corr([(x, o), (o, y)])
            bins = form_factors(k, 1)
            print(
                mesh,
                "edge, diagonal, m(Q1):",
                "%.12f %.12f %.12f" % (c1, c2, local_mag(bins, math.log(2) / 2)),
            )
