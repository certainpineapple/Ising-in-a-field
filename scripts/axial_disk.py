"""Thermal disk in one lattice direction only. Exact rational strip jets.

q_x**2 = Yx, q_y**2 = Yy.  X=exp(-2H) is denoted by x. Only the
vertical coupling moves with s. The hot/cold endpoints use orthogonal
transfer directions. The endpoint recurrence uses O(poly(n)*2**n) arithmetic operations.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
import numpy as np

from two_temperatures import (
    physical,
    inv,
    add,
    scale,
    mul,
    powers,
    log_series,
    rough_log,
)
from rational_functions import rational_root
from thermal_schur import exp_zero, reduce_jets, interval, subtract
from schur_fixed import fixed_interval
from strip_bounds import decimal_end


def coeff_y(b, s):
    """Y(s) = 1/2 + b/(2+2b^2) * (s+1/s)."""
    unit = [F(1, 2)] + [F(0)] * (len(s) - 1)
    if not b:
        return unit
    return add(unit, scale(add(s, inv(s)), b / (2 * (1 + b * b))))


def kron2(vec, C, m):
    """A Kronecker power acting on the final axis."""
    a, b, c, d = C
    v = vec.copy()
    for i in range(m):
        w = v.reshape(-1, 2, 1 << i)
        u0, u1 = w[:, 0].copy(), w[:, 1].copy()
        w[:, 0], w[:, 1] = a * u0 + b * u1, c * u0 + d * u1
    return v


def cold_action(v, y, m):
    """Series action of [[1,Y(s)],[1,1]]^tensor m in the spin basis."""
    p = v.copy()
    for i in range(m):
        w = p.reshape(len(p), -1, 2, 1 << i)
        u0, u1 = w[:, :, 0].copy(), w[:, :, 1].copy()
        w[:, :, 1] = u0 + u1
        for j, a in enumerate(y[: len(p)]):
            if a:
                w[j:, :, 0] += a * u1[: len(p) - j]
    return p


def solve_cold(rhs, diag, m, initial):
    """Solve (I-T0) v=rhs with pivot v[0]=initial. T0[A,S]=1_{S subset A}d[S]."""
    v = rhs.copy()

    def recurse(i, size):
        if size == 1:
            v[i] = v[i] / (1 - diag[i]) if i else initial
            return
        s = size // 2
        old = v[i : i + s].copy()
        recurse(i, s)
        v[i + s : i + size] += v[i : i + s] - old
        recurse(i + s, s)

    if rhs[0]:
        raise ArithmeticError("nonzero pivot constraint")
    recurse(0, 1 << m)
    return v


def endpoint(b, Yx, n, hot, m=None):
    """Return s0, jet of M, jet of exp(2F)/(1-s^2) about s0.

    The derivative that defines M acts only on the physical site weights.
    For the hot endpoint the discriminant must be a rational square.
    For b=0 this function supplies an independent high-order test of merged().
    """
    b, Yx = F(b), F(Yx)
    if not (abs(b) < 1 and 0 < Yx <= 1 and n >= 1) or (hot and not b):
        raise ValueError("invalid endpoint parameters")
    m = max(3, n + 1) if m is None else m
    if m < 3:
        raise ValueError("circumference must be at least 3")
    N = 1 << m
    a = b if hot else -b
    s = [a, F(1)] + [F(0)] * (n - 1)
    y = coeff_y(b, s)
    sx = powers(s, m)
    counts = [i.bit_count() for i in range(N)]
    runs = [(i ^ (i >> 1 | (i & 1) << (m - 1))).bit_count() // 2 for i in range(N)]
    h = np.array([-2 * c for c in counts], dtype=object)
    if hot:
        assert y[0] == 1
        d = rational_root((1 - a) ** 2 + 4 * a * Yx)
        top, other = (1 + a + d) / 2, (1 + a - d) / 2
        # U=[[1,Yx],[1,1]] diag(1,a). C consists of the two right eigenvectors.
        C = (top - a, other - a, F(1), F(1))
        # left transform C^{-1} [[1,Yx],[1,1]] / top
        B = (
            (1 - other + a) / (d * top),
            (Yx - other + a) / (d * top),
            (top - a - 1) / (d * top),
            (top - a - Yx) / (d * top),
        )
        yp = powers(y, m // 2)
        cache = {(i, j): mul(sx[i], yp[j]) for i, j in set(zip(counts, runs))}
        diag = np.array([(other / top) ** i for i in counts], dtype=object)
    else:
        assert not b or not y[0]
        top = F(1)
        cache = {(i, j): scale(sx[i], Yx**j) for i, j in set(zip(counts, runs))}
        diag = np.array([cache[i, j][0] for i, j in zip(counts, runs)], dtype=object)
    weights = np.array(
        [cache[i, j] for i, j in zip(counts, runs)], dtype=object
    ).T.copy()

    def apply(v, limit, derivative=False):
        z = kron2(v, C, m) if hot else v
        if derivative:
            z = z * h
        values = weights[: limit + 1] * z
        return kron2(values, B, m) if hot else cold_action(values, y, m)

    def solve(rhs, pivot=F(0)):
        if hot or not b:
            if rhs[0]:
                raise ArithmeticError("nonzero pivot constraint")
            # At b=0 the matrix has the single nonzero column T0[:,0].
            v = rhs.copy()
            if hot:
                v[1:] /= 1 - diag[1:]
            elif pivot:
                v += pivot
            v[0] = pivot
            return v
        return solve_cold(rhs, diag, m, pivot)

    future = np.full((n + 1, N), F(0), dtype=object)
    response = future.copy()
    eig, der = [F(1)], []
    vs, ds = [], []
    for k in range(n + 1):
        rhs = future[k].copy()
        if k:
            for j in range(1, k):
                rhs -= eig[j] * vs[k - j]
            eig.append(rhs[0])
            rhs -= eig[k] * vs[0]
        vs.append(solve(rhs, F(not k)))
        response[k:] += apply(vs[k], n - k, True)
        rhs = response[k].copy()
        for j in range(k):
            rhs -= der[j] * vs[k - j] + eig[k - j] * ds[j]
        der.append(rhs[0])
        rhs -= der[k] * vs[0]
        ds.append(solve(rhs))
        if k < n:
            future[k + 1 :] += apply(vs[k], n - k)[1:]
            response[k + 1 :] += apply(ds[k], n - k)[1:]

    p = exp_zero(scale(log_series(eig), F(2, m)))
    one = [F(1)] + [F(0)] * n
    R = scale(mul(p, inv(add(one, scale(mul(s, s), -1)))), top**2)
    M = add(one, scale(mul(der, inv(eig)), F(1, m)))
    return a, M, R


def field_table(order, Yx, Yy):
    """Strong-field f through X^order using rectangles of perimeter <=2(order+1)."""
    out = [F(0)] * (order + 1)
    for w in range(1, (order + 1) // 2 + 1):
        for Y, Z in ((Yx, Yy), (Yy, Yx)):
            v = np.full((order + 1, 1 << w), F(0), dtype=object)
            v[0, 0] = F(1)
            rows = [
                (s.bit_count(), Y ** (s & ~(s << 1)).bit_count()) for s in range(1 << w)
            ]
            for h in range(1, order + 2 - w):
                v = kron2(v, (F(1), F(1), Z, F(1)), w)
                for s, (k, f) in enumerate(rows):
                    if k:
                        v[k:, s] = v[:-k, s] * f
                        v[:k, s] = F(0)
                j = order + 1 - w - h
                if h >= w and j <= 3:
                    c = F((-1) ** j * comb(3, j), 2 if h == w else 1)
                    out = add(out, scale(log_series(list(v.sum(axis=1))), c))
    return out


def merged(Yx, n):
    f = field_table(2 * n + 1, F(Yx), F(1, 2))
    v = [F(1)] + [-2 * j * f[j] for j in range(1, len(f))]
    log_r = [2 * x + (F(2, j) if j and not j % 2 else 0) for j, x in enumerate(f)]
    return F(0), v, exp_zero(log_r)


@lru_cache(None)
def jets(b, Yx, n):
    if n < 1:
        raise ValueError("positive order required")
    if not b:
        nodes = [merged(Yx, n)]
    else:
        nodes = [endpoint(b, Yx, n, hot) for hot in (False, True)]
    return tuple([(x, r[k]) for x, *r in nodes] for k in (0, 1))


def root_box(a, bits):
    den = 1 << bits
    p = isqrt(a.numerator * den**2 // a.denominator)
    return F(p, den), F(p + 1, den)


def anchor_weights(b, Yx, bits=90):
    """Explicit lower bounds for both endpoint atoms, no angular integration."""
    k = b / (1 + b * b)

    def chain(s, y):
        return (1 + s + root_box((1 - s) ** 2 + 4 * s * y, bits)[0]) / 2

    def mass(Y):
        return max(chain(Y, Yx), chain(Yx, Y)) ** 2 / 4

    Y = F(1, 2) - k
    q = min(F(1), root_box(min(Y, Yx), bits)[1])
    return mass(F(1, 2) + k), mass(Y) * (1 - q) / (1 + q)


def box(b, x, n, Yx=None, bits=105, fixed=90, anchors=True):
    """Output bounds for p=(Kx+Ky+H)+F and M. Isotropic if Yx omitted."""
    b, x = F(b), F(x)
    Yy, rho = physical(b, x)
    Yx = F(Yx) if Yx is not None else Yy

    def schur(j):
        return fixed_interval(j, x, fixed) if fixed else interval(reduce_jets(j), x)

    mj, rj = jets(b, Yx, n)
    ml, mu = schur(mj)
    weights = anchor_weights(b, Yx, bits) if anchors else (F(0), F(0))
    l, u = schur([(z, subtract(t, z, weights)) for z, t in rj])
    known = -subtract([F(0)], x, weights)[0]
    l, u = l + known, u + known
    # exp(4p) = exp(4F) / (Yx Yy X^2)
    factor = (1 - x * x) ** 2 / (Yx * Yy * x * x)
    unit = 1 << bits
    c = x * Yx * Yy
    a = max(factor * l * l, (1 + c) ** 4 / (c * x))
    d = min(factor * u * u, (1 + x) ** 4 / (c * x))
    ml, mu = max(ml, (1 - x) / (1 + x)), min(mu, (1 - c) / (1 + c))
    if a > d or ml > mu:
        raise ArithmeticError("conflicting physical bounds")
    low = F(a * unit // 1, unit) or a
    high = -F((-d * unit) // 1, unit)
    return (rough_log(low, bits)[0] / 4, rough_log(high, bits)[1] / 4), (
        ml,
        min(mu, F(1)),
    )


if __name__ == "__main__":
    import sys

    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for b, x in (
        (F(-1, 3), F(4, 5)),
        (F(-1, 5), F(4, 13)),
        (F(1, 5), F(4, 13)),
        (F(-5, 12), F(4, 9)),
        (F(5, 12), F(4, 9)),
    ):
        y, rho = physical(b, x)
        print("b,x,Y,rho", b, x, y, rho, flush=True)
        for key, (l, u) in zip(("p", "M"), box(b, x, n)):
            print(
                key,
                decimal_end(l, False, 22),
                decimal_end(u, True, 22),
                float(u - l),
                flush=True,
            )
