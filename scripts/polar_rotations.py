"""Two-dimensional Gaussian reference for the midpoint expansion.

Finite matrices (open x, periodic y) check identities. Fourier quadrature
avoids any spin sum. Floating point results are not interval certificates.
"""

from itertools import product
import math
import numpy as np
from polar_series import parameters


def tilt(K, H):
    q, c, rho = parameters(K, H)
    z = math.exp(-2 * H)
    # Half the distance to the upper limit R=z, capped to stay below sqrt(rho).
    b = 0.5 * min(math.sqrt(rho), (z - rho) / (1 + z + math.sqrt((1 + z) * (1 + rho))))
    return q, c, rho, b


def radius(c, rho, b, delta=0.0):
    t = math.exp(delta)
    if c * t >= 1:
        return math.inf
    s = (t - c) / (1 - c * t)
    if b * s >= 1:
        return math.inf
    return (2 * b * s + abs(rho - b * b) * s * s) / (1 - b * s) ** 2


def layer_matrices(w, h, q):
    """Black-to-white skew generators and the two horizontal rotations."""
    if h < 4 or h % 2:
        raise ValueError("Use an even vertical circumference >=4")
    n = w * h
    layers = []
    edges = []
    for dx, dy in ((0, 1), (-1, 0), (0, -1), (1, 0)):
        mat = np.zeros((n, n)) if dy else np.eye(n)
        for y in range(h):
            for x in range(w):
                if (x + y) % 2 or not 0 <= x + dx < w:
                    continue
                i, j = x + w * y, x + dx + w * ((y + dy) % h)
                if dy:
                    mat[i, j], mat[j, i] = 1, -1
                    offset = n if dy < 0 else 0
                    edges.append((i + offset, j + offset))
                else:
                    r = math.sqrt(1 - q * q)
                    mat[i, i], mat[j, j] = q, q
                    mat[i, j], mat[j, i] = r, -r
        layers.append(mat)
    return layers, edges


def matrix(layers, c, b, source=0.0):
    jn, rw, js, re = layers
    eye = np.eye(jn.shape[-1])
    x = np.exp(-source)
    top = np.concatenate((eye + c * b * jn, -x * ((c * eye + b * jn) @ rw)), axis=-1)
    bot = np.concatenate((x * ((c * eye + b * js) @ re), eye + c * b * js), axis=-1)
    return np.concatenate((top, bot), axis=-2)


def finite_data(w, h, q, c, b, source=0.0):
    layers, edges = layer_matrices(w, h, q)
    mat = matrix(layers, c, b, source)
    delta = matrix(layers, c, 1.0, source) - matrix(layers, c, 0.0, source)
    ix = np.array(edges).flatten()
    return np.linalg.det(mat), (delta @ np.linalg.inv(mat))[np.ix_(ix, ix)]


def finite_average(base, B, b, rho, v):
    """For tiny tests. A selected pair contributes its second moment."""
    n = B.shape[0] // 2
    value = 0.0
    for selected in product(range(4), repeat=n):
        ix = [2 * i + j for i, x in enumerate(selected) for j in (0, 1) if x & (1 << j)]
        k = selected.count(3)
        one = n - selected.count(0) - k
        value += (
            (-v * b) ** one
            * (v * (rho + b * b)) ** k
            * np.linalg.det(B[np.ix_(ix, ix)])
        )
    return base * value


def finite_binary(base, B, b, rho):
    """Uniform average of the two real sign choices per edge, v=1 only."""
    n = B.shape[0] // 2
    omega = np.array(list(product((math.sqrt(rho), -math.sqrt(rho)), repeat=n)))
    return (
        base
        * np.linalg.det(
            np.eye(2 * n) + (omega - b).repeat(2, axis=1)[:, :, None] * B
        ).mean()
    )


def fourier_data(q, c, b, L, source=0.0):
    k = 2 * math.pi * np.arange(L) / L
    x, y = np.meshgrid(k, k, indexing="ij")

    def skew(phi):
        z = np.exp(1j * phi)
        return np.stack(
            (np.stack((0 * z, z), -1), np.stack((-np.conj(z), 0 * z), -1)), -2
        )

    def rotation(phi):
        return q * np.eye(2) + math.sqrt(1 - q * q) * skew(phi)

    layers = skew(-y), rotation(-x - y), skew(-x), rotation(0 * x)
    mat = matrix(layers, c, b, source)
    delta = matrix(layers, c, 1.0, source) - matrix(layers, c, 0.0, source)
    symbol = delta @ np.linalg.inv(mat)
    # The two rows at each marked vertex are black and the white endpoint.
    shifts = np.stack(
        (np.ones_like(x), np.exp(-1j * y), np.ones_like(x), np.exp(-1j * x)), axis=-1
    )
    symbol = shifts[..., :, None] * symbol * np.conj(shifts[..., None, :])
    return np.log(np.linalg.det(mat)).real.mean() / 2, np.fft.ifft2(
        symbol, axes=(0, 1)
    ).real


def first_two(K, H, L=32, b=None, source=0.0):
    """Bulk constant and first two log coefficients by momentum quadrature."""
    q, c, rho, b0 = tilt(K, H)
    b = b0 if b is None else b
    bulk, B = fourier_data(q, c, b, L, source)
    one = []
    for i in (0, 2):
        ix = [i, i + 1]
        one += [([i], -b), ([i + 1], -b), (ix, rho + b * b)]
    c1, c2 = 0.0, 0.0
    for ix, w in one:
        part = np.linalg.det(B[0, 0][np.ix_(ix, ix)])
        c1 += w * part
        if len(ix) == 2:
            c2 -= b * b * part
    rev = (-np.arange(L)) % L
    for (ix, w), (iy, v) in product(one, repeat=2):
        x0 = B[0, 0][np.ix_(ix, ix)]
        y0 = B[0, 0][np.ix_(iy, iy)]
        pair = np.empty((L, L, len(ix) + len(iy), len(ix) + len(iy)))
        n = len(ix)
        pair[..., :n, :n], pair[..., n:, n:] = x0, y0
        pair[..., :n, n:] = B[..., ix, :][..., iy]
        pair[..., n:, :n] = B[rev[:, None], rev[None, :]][..., iy, :][..., ix]
        # Subtract the product of the two one-vertex determinant sums.
        con = np.linalg.det(pair) - np.linalg.det(x0) * np.linalg.det(y0)
        c2 += 0.5 * w * v * con.sum()
    p0 = 2 * K + H + source - math.log1p(c * c * rho) + bulk
    return p0, c1 / 2, c2 / 2


if __name__ == "__main__":
    for K, H in [(math.log(2) / 2,) * 2, (0.04, 0.4), (0.3, 1.2), (0.45, 0.1)]:
        q, c, rho, b = tilt(K, H)
        print("K H b rho R z", K, H, b, rho, radius(c, rho, b), math.exp(-2 * H))
        for val in (0.0, b):
            print("b p0, p1, p2", val, *first_two(K, H, b=val))
