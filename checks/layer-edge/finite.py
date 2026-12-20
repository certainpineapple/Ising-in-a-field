"""Run with Python 3.10+ and NumPy. Full finite rings only, no plane extrapolation."""
from math import comb
import numpy as np


def geometry(n):
    return np.array([[(s >> i) & 1 for i in range(n)]
                     for s in range(1 << n)], dtype=float)


def conditional_basis(bits, psi, order):
    prob = psi**2
    past = np.zeros(len(bits), dtype=int)
    z = np.empty_like(bits)
    for i in order:
        p = (np.bincount(past, weights=prob*bits[:, i]) /
             np.bincount(past, weights=prob))[past]
        z[:, i] = (bits[:, i]-p)/np.sqrt(p*(1-p))
        past = 2*past + bits[:, i].astype(int)
    return np.column_stack([psi*z[:, a.astype(bool)].prod(axis=1) for a in bits])


def comparator(rows, y):
    j = rows[0].sum()
    n = rows.shape[1]
    ix = {tuple(a): i for i, a in enumerate(rows)}
    hops = np.zeros((len(rows), len(rows)))
    for i, a in enumerate(rows):
        for x in np.flatnonzero(a):
            for dst in ((x-1) % n, (x+1) % n):
                b = a.copy()
                b[x], b[dst] = 0, 1
                if tuple(b) in ix:
                    hops[i, ix[tuple(b)]] += 1
    d = 2*j*np.eye(len(rows)) - hops
    c = np.diag((rows*np.roll(rows, 2, axis=1)).sum(axis=1))
    assert np.all((d-2*c).sum(axis=1) == 0)
    if j > 1:
        assert np.linalg.eigvalsh(d)[0] > 0
    return np.linalg.eigvalsh((1-y)/y*c - d)[::-1]


def run(n, y, x):
    bits = geometry(n)
    size = bits.sum(axis=1)
    e = (bits*np.roll(bits, 1, axis=1)).sum(axis=1)
    # Direct spin Boltzmann matrix and an independent incidence factorization.
    spin = 1-2*bits
    k, h = -np.log(y)/4, -np.log(x)/2
    r = (k*((spin*np.roll(spin, 1, axis=1)).sum(axis=1)-n)
         + h*(spin.sum(axis=1)-n))/2
    t = np.exp(r[:, None]+r[None, :]+k*(spin@spin.T-n))
    f = ((x**(size/2)*y**(size-e/2))[:, None] *
         ((bits@bits.T) == size[None, :]) * (1/y-1)**(size/2))
    np.testing.assert_allclose(t, f@f.T, rtol=1e-12, atol=0)
    roots = np.linalg.svd(f, compute_uv=False)**2
    roots /= roots[0]
    if n == 7 and x == .01:
        _, vec = np.linalg.eigh(t)
        psi = abs(vec[:, -1])
        a, b = [conditional_basis(bits, psi, o) for o in
                (range(n), reversed(range(n)))]
        for z in (a, b, a.T@b):
            np.testing.assert_allclose(z.T@z, np.eye(len(z)), atol=2e-10)
    al = y*(1-y)
    errors = []
    counts = []
    for j in (1, 2, 3):
        valid = bits[(size == j) & (e == 0)]
        end = sum(comb(n, i) for i in range(j+1))
        block = roots[end-len(valid):end]
        obs = (block/(al*x)**j - 1)/x
        target = j*(2*y*(1-2*y)+2*al) + al*comparator(valid, y)
        errors.append(max(abs(obs-target)))
        if j > 1:
            # Finite-ring proxy only, using the first gap on this same ring.
            counts.append(int((roots >= roots[1]**j).sum()) - (end-len(valid)))
    return np.array(errors), counts


if __name__ == '__main__':
    for n in (7, 8):
        for y in (.2, .25, 1/3, .5):
            coarse, _ = run(n, y, .01)
            fine, counts = run(n, y, .001)
            print(n, 'Y', y, 'max derivative errors', coarse, '->', fine,
                  'proxy excess j=2,3', counts)
            assert np.all(fine < .2*coarse)
            if y > 1/3:
                assert counts == [0, 0]
