"""Independent row factorization of one corner and exact cone spin sums.
Bit zero is the site nearest the center.
"""

from fractions import Fraction as F
from itertools import product
import numpy as np
from corner_exterior import make, edge


def kron(matrices):
    a = np.array([[1]], dtype=object)
    for g in matrices:
        a = np.kron(g, a)
    return a


def factor(n, q, r, s):
    """Return F and the basis W. Site fugacity X=s*s. Bit 0 is nearest."""
    V = np.array([[1, q], [0, r]], dtype=object)
    G = V.T @ V
    W = kron([V] * n)
    R = W.T.copy()
    eye = np.eye(2, dtype=object)
    for j in range(n):
        if j:
            R = kron([eye] * j + [G] * (n - j)) @ R
        for t in range(1 << n):
            x = t >> j
            R[t] *= s ** (2 * x.bit_count() - (x & 1)) * q ** (
                (x ^ (x >> 1)).bit_count()
            )
    return R, W


def graphs(n, l):
    """One seam per copy, including loops and double edges."""
    links = []
    for sheet in range(l):

        def v(i, j):
            return n * n * sheet + i + n * j

        for i, j in product(range(n), repeat=2):
            links.extend(
                [
                    (v(i, j), v(i + 1, j) if i + 1 < n else None),
                    (v(i, j), v(i, j + 1) if j + 1 < n else None),
                ]
            )
        for i in range(n):
            links.append((v(i, 0), n * n * ((sheet + 1) % l) + i * n))
    return links


def sum_spins(n, l, q, X):
    links = graphs(n, l)
    count = {}
    for S in range(1 << (n * n * l)):
        b = sum(
            ((S >> v) & 1) ^ ((S >> w) & 1 if w is not None else 0) for v, w in links
        )
        idx = (S.bit_count(), b, S & 1)
        count[idx] = count.get(idx, 0) + 1
    Z = P = 0
    for (d, b, root), c in count.items():
        z = c * X**d * q**b
        Z += z
        P += (1 - 2 * root) * z
    return Z, P


def check(n, a=3, b=4, c=5, s=F(2, 3)):
    q, r = F(a, c), F(b, c)
    assert q * q + r * r == 1
    X = s * s
    R, W = factor(n, q, r, s)
    A = R.T @ R
    direct = np.array(edge(make(n, q, X), q, r), dtype=object)
    assert (A == direct).all()
    O = kron(
        [np.array([[1, -2 * q / r], [0, -1]], dtype=object)]
        + [np.eye(2, dtype=object)] * (n - 1)
    )
    assert (O @ A == A @ O.T).all()
    P = np.eye(1 << n, dtype=object)
    cases = 0
    for l in range(1, min(6, 16 // (n * n)) + 1):
        P = P @ A
        z, t = sum_spins(n, l, q, X)
        assert (np.trace(P), np.trace(O @ P)) == (z, t), (n, l)
        cases += 1
    return cases
