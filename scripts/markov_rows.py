"""Stationary row interpolation.  qx,qy are disagreement weights and z is
the down-spin activity.  Exact Fractions work for rational row parameters.
"""

import math
from fractions import Fraction as F
import numpy as np
from rational_functions import log_interval, rational_root
from strip_bounds import decimal_end


def parameters(qx, z, sqrt=math.sqrt):
    if not (0 < qx < 1 and 0 < z < 1):
        raise ValueError("require 0<qx,z<1")
    delta = sqrt((1 - z) ** 2 + 4 * z * qx * qx)
    R = 4 * z * qx * qx / (delta + 1 - z) ** 2
    lam = 4 * z * (1 - qx * qx) / (1 + z + delta) ** 2
    return R, lam


def triangular(rhs, diagonal, counts, lam, initial):
    """Solve (I-T0)x=rhs, x(empty)=initial, using nested subcubes.
    Pairs in the last dimension carry value and physical field derivative.
    """
    x = rhs.copy()

    def nested(a, b):
        if b - a == 1:
            if a:
                d = diagonal[a]
                x[a, 0] /= 1 - d
                x[a, 1] = (x[a, 1] - 2 * int(counts[a]) * d * x[a, 0]) / (1 - d)
            else:
                x[a] = (initial, 0 * initial)
            return
        mid = (a + b) // 2
        old = x[a:mid].copy()
        nested(a, mid)
        x[mid:b] += (1 - lam) * (x[a:mid] - old)
        nested(mid, b)

    nested(0, len(rhs))
    return x


def taylor_action(vec, order, lam, weights, counts, m):
    """Return T_j times vec for all 0<=j<=order, including source derivative."""
    base = vec.copy()
    base[:, 1] -= 2 * counts * base[:, 0]
    base *= weights[:, None]
    terms = [base]
    for bit in range(m):
        next_terms = []
        for j in range(min(bit + 1, order) + 1):
            temp = np.zeros_like(base)
            x = temp.reshape(-1, 2, 1 << bit, 2)
            if j < len(terms):
                a = terms[j].reshape(x.shape)
                x[:, 0] = a[:, 0]
                x[:, 1] = (1 - lam) * a[:, 0] + lam * a[:, 1]
            if j:
                a = terms[j - 1].reshape(x.shape)
                x[:, 0] += lam * a[:, 0] + (1 - lam) * a[:, 1]
                x[:, 1] += a[:, 1]
            next_terms.append(temp)
        terms = next_terms
    return terms


def times(pair, vec):
    v = pair[0] * vec
    v[..., 1] += pair[1] * vec[..., 0]
    return v


def coefficients(qy, lam, n, m=None):
    """Coefficients per site of log Perron root and its field derivative.
    m>n yields the plane. m<=n permits separate cylinder tests.
    """
    m = max(n + 1, 3) if m is None else m
    if m < 3 or n < 1 or not (0 < lam < 1 and 0 < qy <= 1):
        raise ValueError("invalid row parameters")
    size = 1 << m
    counts = np.array([i.bit_count() for i in range(size)])
    wall = [(i ^ (i >> 1 | (i & 1) << (m - 1))).bit_count() for i in range(size)]
    one = lam**0
    typ = object if isinstance(lam, F) else float
    weights = np.array([qy**u for u in wall], dtype=typ)
    diag = np.array([lam ** int(u) for u in counts], dtype=typ) * weights
    empty = np.full((size, 2), 0 * one, dtype=typ)
    vs = [triangular(empty, diag, counts, lam, one)]
    future = [empty.copy() for _ in range(n + 1)]
    eig = [np.array([one, 0 * one], dtype=typ)]
    jet = [np.array([0 * one, 0 * one], dtype=typ)]
    for k in range(1, n + 1):
        tx = taylor_action(vs[-1], n - k + 1, lam, weights, counts, m)
        for j in range(1, len(tx)):
            future[k - 1 + j] += tx[j]
        rhs = future[k]
        for j in range(1, k):
            rhs -= times(eig[j], vs[k - j])
        eig.append(rhs[0].copy())
        rhs -= times(eig[k], vs[0])
        vs.append(triangular(rhs, diag, counts, lam, 0 * one))
        term = k * eig[k]
        for j in range(1, k):
            term -= m * j * times(jet[j], eig[k - j])
        jet.append(term / (k * m))
    return jet


def enclosure(qx, qy, z, n):
    """Rational inputs requiring a rational square root, H>0."""
    qx, qy, z = F(qx), F(qy), F(z)
    R, lam = parameters(qx, z, rational_root)
    coeff = coefficients(qy, lam, n)
    a, b = log_interval(1 / (qx * qy * z * (1 + lam * R) ** 2))
    p = sum(t[0] * R**k for k, t in enumerate(coeff))
    m = 1 + sum(t[1] * R**k for k, t in enumerate(coeff))
    tail = R ** (n + 1) / (1 - R)
    return (a / 2 + p - tail / (n + 1), b / 2 + p + tail / (n + 1)), (
        m - 2 * tail,
        m + 2 * tail,
    )


if __name__ == "__main__":
    for q, z, n in ((F(9, 16), F(1, 4), 5), (F(4, 21), F(1, 4), 5)):
        print("q,z,R,lambda", q, z, *parameters(q, z, rational_root))
        for key, (lo, hi) in zip(("p", "M"), enclosure(q, q, z, n)):
            print(key, decimal_end(lo, False, 18), decimal_end(hi, True, 18))
