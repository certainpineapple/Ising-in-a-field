"""Rigorous fixed-K information lower bound. Candidate nodes and weights are
read from moment_witness.json. The right inverse is a numerical proposal.
Every inequality and the correction to the exact moments are then checked
with outward bounds. The GHS condition is certified for ALL positive fields.
"""

import json
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import sys

from four_anchors import imaginary_square
from two_temperatures import data
from weak_thermal import zero_pressure
from temperature_bounds import exp_bounds
from measure_certificate import U, HERE, log_lower
from measure_witness import point
from strip_bounds import decimal_end

K = F(11, 25)


def compact(l, u):
    return F(l * U // 1, U), F(-((-u * U) // 1), U)


def log_pair(x, scale=F(1)):
    return F(log_lower(scale, x * U // 1), U), -F(
        log_lower(-scale, -((-x * U) // 1)), U
    )


LOG2 = log_pair(F(2))


@lru_cache(None)
def right_side():
    """Inclusive rational boxes for all 23 exact data."""
    yl, yh = exp_bounds(Decimal("-1.76"), 65)
    moments = [(F(1), F(1))]
    _, field, _ = data(20)
    for j in range(1, 21):
        l = u = F(0)
        for a in reversed(field[j]):
            val = [l * yl, l * yh, u * yl, u * yh]
            l, u = min(val) + a, max(val) + a
        moments.append(compact(-j * u, -j * l))
    l, u = zero_pressure("0.44", 6800000)
    moments.append(compact(l - 2 * K - LOG2[1], u - 2 * K - LOG2[0]))
    # B(Y) decreases for 0<Y<1: both its prefactor and exponential do.
    lo = imaginary_square(yh, 256, 108)[0]
    hi = imaginary_square(yl, 256, 108)[1]
    moments.append(
        compact(log_pair(lo, F(1, 2))[0] - LOG2[1], log_pair(hi, F(1, 2))[1] - LOG2[0])
    )
    return moments


def column(x):
    if not 0 < x < 1:
        raise ValueError("open interval required")
    t = 1 - 2 * x
    v = [F(1), t]
    for j in range(2, 21):
        v.append(2 * t * v[-1] - v[-2])
    return [compact(a, a) for a in v] + [log_pair(x, F(1, 2)), log_pair(1 - x, F(1, 2))]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def matrix_norm(rows):
    return max(sum(map(abs, r)) for r in rows)


def proposal(mid):
    """Guess R from the normal equations. The exact defect test decides validity."""
    if "--numpy" in sys.argv:
        import numpy as np

        return [
            [F(float(x)) for x in row]
            for row in np.linalg.pinv(np.array(mid, dtype=float))
        ]
    with localcontext() as ctx:
        ctx.prec = 80
        a = [
            [Decimal(x.numerator) / Decimal(x.denominator) for x in row] for row in mid
        ]
        n = len(a)
        aug = [[dot(row, other) for other in a] + row for row in a]
        # Solve (A A^T) R^T = A. Pivoting is only for the numerical proposal.
        for j in range(n):
            i = max(range(j, n), key=lambda k: abs(aug[k][j]))
            aug[i], aug[j] = aug[j], aug[i]
            pivot = aug[j][j]
            aug[j] = [x / pivot for x in aug[j]]
            for i in range(n):
                if i != j:
                    v = aug[i][j]
                    aug[i] = [x - v * y for x, y in zip(aug[i], aug[j], strict=True)]
        return [[F(x) for x in row] for row in zip(*(v[n:] for v in aug), strict=True)]


def correct(witness):
    """Enclose weights of some exact solution to the 23 equality constraints."""
    nodes, base = zip(*[(F(x), F(w)) for x, w in witness["atoms"]])
    if len(set(nodes)) != len(nodes):
        raise ValueError("duplicate support")
    if min(base) <= 0:
        raise ValueError("nonpositive candidate")
    A = list(zip(*(column(x) for x in nodes)))
    mid = [[w * (l + h) / 2 for w, (l, h) in zip(base, row)] for row in A]
    err = [[w * (h - l) / 2 for w, (l, h) in zip(base, row)] for row in A]
    rhs = right_side()
    b = [(l + h) / 2 for l, h in rhs]
    # No accuracy or rank assumption about this numerical proposal.
    R = proposal(mid)
    rho = matrix_norm(R)
    delta = matrix_norm(err)
    defect = (
        matrix_norm(
            [
                [int(i == j) - dot(row, col) for j, col in enumerate(zip(*R))]
                for i, row in enumerate(mid)
            ]
        )
        + delta * rho
    )
    if defect >= 1:
        raise ValueError("no right inverse certified")
    residual = [v - sum(row) for v, row in zip(b, mid)]
    guess = [1 + dot(row, residual) for row in R]
    rad = max(
        abs(v - dot(row, guess)) + (u - l) / 2 for v, row, (l, u) in zip(b, mid, rhs)
    )
    rad += delta * max(map(abs, guess))
    rel = rho * rad / (1 - defect)
    boxes = [compact(w * (s - rel), w * (s + rel)) for w, s in zip(base, guess)]
    if any(l <= 0 for l, u in boxes):
        raise ValueError("lost positivity after correction")
    return list(zip(nodes, boxes)), defect, rel


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def upper_polynomial(atoms):
    """Integer coefficientwise upper bound for U times the numerator of
    M''/(2*sinh(h)*cosh(h)) after clearing all (p_i+q_i*y)^3 factors."""
    prod, total = [1], []
    for x, (l, h) in atoms:
        p, q = x.numerator, x.denominator
        a, b = l * U, h * U
        assert a.denominator == b.denominator == 1
        a, b = int(a), int(b)
        c = q * p * (2 * p - 3 * q)
        d = q * q * (q - 2 * p)
        term = [a * c, max(a * d, b * d)]
        factor = [p**3, 3 * p * p * q, 3 * p * q * q, q**3]
        left = mul(total, factor) if total else [0, 0]
        total = [v + w for v, w in zip(left, mul(prod, term), strict=True)]
        prod = mul(prod, factor)
    return total


def check_nonpositive(p, depth=100):
    """Bernstein upper coefficients for (1-z)^d P(z/(1-z)), z in [0,1].
    Each de Casteljau average is rounded UP. Enclose both halves.
    """
    deg = len(p) - 1
    row = [v * factorial(i) * factorial(deg - i) for i, v in enumerate(p)]

    def go(v, d):
        if max(v) <= 0:
            return 1
        if d == 0 or v[0] > 0 or v[-1] > 0:
            raise ValueError("could not certify GHS everywhere")
        a, b = [v[0]], [v[-1]]
        while len(v) > 1:
            v = [(x + y + 1) // 2 for x, y in zip(v, v[1:])]
            a.append(v[0])
            b.append(v[-1])
        return go(a, d - 1) + go(b[::-1], d - 1)

    return go(row, depth)


def observables(atoms, h):
    mlo, mhi = F(0), F(0)
    plo, phi = 2 * K + LOG2[0], 2 * K + LOG2[1]
    for x, (a, b) in atoms:
        v = point(x, h)
        l, u = v["m"]
        mlo += a * l
        mhi += b * u
        l, u = v["log"]
        plo += min(a * l, b * l)
        phi += max(a * u, b * u)
    return compact(mlo, mhi), compact(plo, phi)


def validate(table, witness):
    if F(table["K"]) != K or table["n"] != 20:
        raise ValueError("wrong comparison table")
    atoms, defect, rel = correct(witness)
    poly = upper_polynomial(atoms)
    cells = check_nonpositive(poly)
    for r in table["values"]:
        for key, (l, u) in zip(("m", "p"), observables(atoms, r["H"])):
            a, b = map(F, r[key])
            if not a <= l <= u <= b:
                raise ValueError((r["H"], key, float(l - a), float(b - u)))
    return (
        observables(atoms, witness["target"]),
        len(atoms),
        len(poly) - 1,
        cells,
        defect,
        rel,
    )


def all_witnesses():
    table = json.loads((HERE / "fixed_field_table.json").read_text(encoding="utf-8"))
    result = {}
    for w in json.loads((HERE / "moment_witness.json").read_text(encoding="utf-8")):
        if F(w["target"]) != F(1, 100):
            raise ValueError("wrong target")
        result[w["objective"], w["sign"]] = validate(table, w)
    if set(result) != {(k, s) for k in ("m", "p") for s in (1, -1)}:
        raise ValueError("missing witness")
    return result


if __name__ == "__main__":
    for key, (ans, n, degree, count, e, r) in all_witnesses().items():
        print(
            *key,
            n,
            degree,
            count,
            float(e),
            float(r),
            *[
                (str(decimal_end(l, False, 12)), str(decimal_end(u, True, 12)))
                for l, u in ans
            ],
        )
