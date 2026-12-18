"""Exhaustive small-graph checks and a separate conditional sine-Gordon evaluation."""

import numpy as np


def graph_sources(n, m, K):
    """Zero-field correlations on the free n by m box by a Walsh transform."""
    mask = np.arange(1 << (n * m))
    bits = (mask[:, None] >> np.arange(n * m)) & 1
    spin = 1.0 - 2 * bits.reshape(-1, n, m)
    bonds = (spin[:, :, :-1] * spin[:, :, 1:]).sum(axis=(1, 2)) + (
        spin[:, :-1, :] * spin[:, 1:, :]
    ).sum(axis=(1, 2))
    prob = np.exp(K * bonds)
    prob /= prob.sum()
    corr = prob.copy()
    for j in range(n * m):
        block = corr.reshape(-1, 2, 1 << j)
        x, y = block[:, 0], block[:, 1]
        x[:], y[:] = x + y, x - y
    corr[bits.sum(axis=1) % 2 == 1] = 0.0
    return bits, prob, corr


def coefficients(bits, corr, v):
    count = bits.sum(axis=1)
    flip = np.arange(len(count)) ^ 1
    return np.stack([v**count * corr, v**count * corr[flip], v ** count[flip] * corr])


def enumerate_codes(bits, coeff, r):
    n = bits.shape[1]
    # For these checks the graph has at most six vertices, r <= 2.
    codes = np.arange(1 << (r * n))
    rows = (codes[:, None] >> (n * np.arange(r))) & ((1 << n) - 1)
    kernel = (np.matmul(bits[rows], bits.T) % 2 == 0).all(axis=1)
    return rows, (1 << r) * kernel @ coeff.T


def direct_sign_sum(bits, prob, v, indices):
    """Sum over labels in spin space, retaining repetitions at deficient rank."""
    labels = (np.arange(1 << len(indices))[:, None] >> np.arange(len(indices))) & 1
    signs = 1.0 - 2 * ((labels @ bits[indices]) % 2)
    spins = 1.0 - 2 * bits
    z = prob * np.prod(1 + v * signs[:, None] * spins, axis=-1)
    return [
        z.sum(),
        np.sum(z * spins[:, 0]),
        np.sum(z * spins[:, 0] * signs[:, 0, None]),
    ]


def conditional_plasma():
    """Conditional numerical estimate from a field-theory mass and fugacity relation."""
    import mpmath as mp

    with mp.workdps(45):
        A = 2 ** (mp.mpf(5) / 24) * mp.exp(3 * mp.diff(mp.zeta, -1))
        z = A / mp.sqrt(2)
        g = mp.gamma
        mass = (
            2
            * g(mp.mpf(1) / 14)
            / (mp.sqrt(mp.pi) * g(mp.mpf(4) / 7))
            * (mp.pi * z * g(mp.mpf(7) / 8) / g(mp.mpf(1) / 8)) ** (mp.mpf(4) / 7)
        )
        pressure = mass**2 / 4 * mp.tan(mp.pi / 14)
        limit = (8 * pressure / 7) ** (mp.mpf(7) / 15)
        return A, z, mass, pressure, limit


if __name__ == "__main__":
    import mpmath as mp

    bits, prob, corr = graph_sources(3, 2, np.log(2) / 2)
    c = coefficients(bits, corr, 1 / 3)
    rows, values = enumerate_codes(bits, c, 2)
    print("all", len(rows), "binary matrices with 2 rows on the 3 by 2 box")
    print("means", values.mean(axis=0), "formula", c.sum(axis=1) + 3 * c[:, 0])
    print("variances", values.var(axis=0), "formula", 3 * (c[:, 1:] ** 2).sum(axis=1))
    print("Conditional only. A, z, mass, plasma pressure, amplitude upper estimate")
    for x in conditional_plasma():
        print(mp.nstr(x, 18))
