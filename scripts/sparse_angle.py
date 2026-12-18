"""Compare all projections with the square-box zero-field source expansion."""

import numpy as np
from plane_kernel import Kernel, TC, serpentine


def path_corr(kernel, sites):
    # Connect pairs by shortest rectilinear paths, with cancellations mod 2.
    if len(sites) % 2:
        return 0.0
    path = set()
    for (x, y), (u, v) in zip(sites[::2], sites[1::2]):
        for i in range(min(x, u), max(x, u)):
            path.symmetric_difference_update([((i, y), (i + 1, y))])
        for j in range(min(y, v), max(y, v)):
            path.symmetric_difference_update([((u, j), (u, j + 1))])
    return kernel.corr(sorted(path))


def sources(kernel, sites):
    """Return coefficients of D and Y without powers of v. Center is handled separately."""
    out = np.zeros(1 << len(sites))
    for i in range(len(out)):
        s = [x for j, x in enumerate(sites) if (i >> j) & 1]
        if len(s) % 2:
            s.append((0, 0))
        out[i] = path_corr(kernel, s)
    return out


def transform(x, up):
    """Subset or superset zeta transform along the last axis."""
    y = np.array(x, copy=True)
    for j in range(y.shape[-1].bit_length() - 1):
        z = y.reshape(-1, 2, 1 << j)
        z[:, int(not up)] += z[:, int(up)]
    return y


def two_outputs(coeff, v, t):
    """Two independent evaluations of the normalized second-moment matrix."""
    n = len(coeff).bit_length() - 1
    use = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(bool)
    d = use.sum(axis=1)
    t = np.broadcast_to(np.asarray(t, dtype=float), (n,))
    if not (0 < v < 1 and np.all((0 < t) & (t <= 1))):
        raise ValueError("need 0<v<1, 0<t<=1")
    q = coeff * v**d * np.stack((v ** (d % 2), v ** (1 - d % 2)))
    mass = q.sum(axis=1)
    pi = np.where(use, t, 1.0 - t).prod(axis=1)
    denom = np.where(use, t, 1.0).prod(axis=1)
    vals = transform(q / denom, False)
    sample = vals / mass[:, None]
    coeffs = transform(q, True) / mass[:, None]
    variance = np.where(use, 1 / t - 1.0, 1.0).prod(axis=1)
    return mass, vals @ pi, (sample * pi) @ sample.T, (coeffs * variance) @ coeffs.T


def projected_sample(kernel, r, v, retained, t):
    """Evaluate only the chosen sites. t is the uniform retention probability."""
    pts = list(retained)
    if (
        len(set(pts)) != len(pts)
        or (0, 0) in pts
        or any(max(abs(i), abs(j)) > r for i, j in pts)
    ):
        raise ValueError("choose distinct noncentral sites inside the box")
    d = np.array([i.bit_count() for i in range(1 << len(pts))])
    return np.stack((v ** (d % 2), v ** (1 - d % 2))) @ (
        sources(kernel, pts) * (v / t) ** d
    )


if __name__ == "__main__":
    kernel = Kernel(TC, 128)
    sites = [x for x in serpentine(1) if x != (0, 0)]
    coeff = sources(kernel, sites)
    for v in (1 / 3, 0.08):
        for t in (1.0, 0.5, v, v / 2):
            mass, _, a, b = two_outputs(coeff, v, t)
            print(
                "v=%.5f t=%.5f ratio=%.8f  D,D=%.8f Y,Y=%.8f D,Y=%.8f"
                % (v, t, mass[1] / mass[0], a[0, 0], a[1, 1], a[0, 1]),
                "abs error %.2g" % abs(a - b).max(),
            )
