"""Shared signs on the two orientations of a path edge, with small-box checks."""

from itertools import product
import math

import numpy as np

from plane_kernel import DIR, Kernel, TC, form_factors, run_kernel, serpentine


def skew_kernel(kernel, edges):
    edges = list(edges)
    matrix = kernel.matrix(edges)
    turns = [DIR.index((u - x, v - y)) for (x, y), (u, v) in edges]
    u = np.exp(-0.25j * np.pi * np.array([k for j in turns for k in (j, j + 2)]))
    a = 1j * u.conj()[:, None] * matrix[np.arange(len(u)) ^ 1] * u
    if a.size and (np.abs(a.imag).max() > 2e-8 or np.abs(a + a.T).max() > 2e-8):
        raise ArithmeticError("orientation or Fourier convention mismatch")
    return 0.5 * (a - a.T).real


def skew_field(m, u, scaled=True):
    l = run_kernel(m, u)
    if scaled:
        r = math.sqrt((1.0 - u) * (1.0 + u))
        # Rescale nonzero entries only, including the continuous limit at u=1.
        l = np.triu(
            u * u * r ** np.maximum(0, np.arange(m)[None, :] - np.arange(m)[:, None])
        )
        l -= r * np.eye(m, k=-1)
    b = np.zeros((2 * m, 2 * m))
    b[::2, 1::2], b[1::2, ::2] = l, -l.T
    return b


def pfaffian(a):
    """Skew elimination with a simultaneous row/column swap for each pivot."""
    a = np.array(a, dtype=float, copy=True)
    n = len(a)
    if n % 2:
        return 0.0
    value = 1.0
    for i in range(0, n, 2):
        k = i + 1 + np.argmax(np.abs(a[i, i + 1 :]))
        if a[i, k] == 0:
            return 0.0
        if k != i + 1:
            a[[i + 1, k]] = a[[k, i + 1]]
            a[:, [i + 1, k]] = a[:, [k, i + 1]]
            value *= -1
        pivot = a[i, i + 1]
        value *= pivot
        x, y = a[i : i + 2, i + 2 :]
        xy = np.outer(x, y)
        a[i + 2 :, i + 2 :] += (xy.T - xy) / pivot
    return value


def signed_sum(a, b, signs):
    n = len(a)
    d = np.repeat(signs, 2)
    eye = np.eye(n)
    return (-1) ** (n // 2) * pfaffian(
        np.block([[a, eye], [-eye, -b * d[:, None] * d]])
    )


def sample_all(a, b):
    if not len(a):
        return np.ones(1)
    # Global sign reversal leaves every sample unchanged.
    return np.array(
        [signed_sum(a, b, (1,) + s) for s in product((-1, 1), repeat=len(a) // 2 - 1)]
    )


if __name__ == "__main__":
    u = 1 / 3
    pts = serpentine(1)
    for t in (1 / 3, TC, 3 / 5):
        kernel = Kernel(t, 96)
        a = skew_kernel(kernel, zip(pts, pts[1:]))
        coeffs = form_factors(kernel, 1).sum(axis=1)
        print("t, direct:", t, np.polynomial.polynomial.polyval(u, coeffs))
        for scaled in (False, True):
            b = skew_field(len(pts) - 1, u, scaled)
            samples = sample_all(a, b)
            print(
                "scaled, mean, relative 2nd moment, min, max:",
                scaled,
                samples.mean(),
                np.mean(samples**2) / samples.mean() ** 2,
                samples.min(),
                samples.max(),
            )
