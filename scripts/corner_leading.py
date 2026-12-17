"""Strong-field comparison. Exact predicted coefficients and scalar check.
Optional trial: real symmetric MPS row update followed by truncation in
the Perron environment, mp arithmetic. No assumption of global optimality.
"""

from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from itertools import count
import json


@lru_cache(None)
def energy_band(e):
    # (subset of positive integers, adjacent-pair penalty)
    out = []

    def step(rest, n, S):
        if not rest:
            out.append((S, sum(i for i in S if i + 1 in S)))
            return
        for j in range(n, (rest + 1) // 2 + 1):
            step(rest - (2 * j - 1), j + 1, S + (j,))

    step(e, 1, ())
    return tuple(sorted(out, key=lambda i: -i[1]))


def first_missed(D, q=F(3, 5)):
    if D < 1 or not 0 < q < 1:
        raise ValueError("need D positive and 0 < q < 1")
    Y = q * q
    n = D
    for e in count(0):
        band = energy_band(e)
        if n < len(band):
            items = band[n:]
            return (
                4 * e,
                sum((Y * (1 - Y)) ** (4 * e) * Y ** (-8 * b) for S, b in items),
                items,
            )
        n -= len(band)


def pressure(q, n):
    a = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )["rows"]
    if n >= len(a):
        raise ValueError("pressure table too short")
    return [0] + [
        sum(c * q ** (2 * i) for i, c in enumerate(row)) / j
        for j, row in enumerate(a[1 : n + 1], 1)
    ]


def scalar(q, r, n=5):
    """Taylor expansion of log F_1 via the implicit optimum."""
    if q * q + r * r != 1:
        raise ValueError("invalid bond parameters")

    def mult(a, b):
        return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(n + 1)]

    def affine(z, a, b):
        return [a + b * z[0]] + [b * t for t in z[1:]]

    def power(z, j):
        y = [F(1)] + [F(0)] * n
        for _ in range(j):
            y = mult(y, z)
        return y

    def shift(z):
        return [F(0)] + z[:-1]

    def logone(z):
        y = [F(0)] * (n + 1)
        for j in range(1, n + 1):
            y = [a + F((-1) ** (j + 1), j) * b for a, b in zip(y, power(z, j))]
        return y

    t = [F(0)] * (n + 1)
    for _ in range(n):
        t = shift(mult(power(affine(t, q, r), 3), affine(t, r, -q)))
    return [
        a - 2 * b
        for a, b in zip(logone(shift(power(affine(t, q, r), 4))), logone(power(t, 2)))
    ]


def update(A, q, r, x, mp):
    s, t = A
    a = (q * s + r * t) * x
    d = s.rows
    out = []
    for j in (q, r):
        M = mp.zeros(2 * d)
        M[:d, :d] = j * q * q * a
        M[:d, d:] = j * q * r * a
        M[d:, :d] = j * q * r * a
        M[d:, d:] = j * r * r * a
        out.append(M)
    out[0][:d, :d] = out[0][:d, :d] + s
    return out


def perron(A, steps, mp):
    M = mp.eye(A[0].rows)
    for _ in range(steps):
        M = sum(Ai * M * Ai.T for Ai in A)
        M /= mp.norm(M)
    return M


def mixed_norm(C, A, mp):
    m, n = C[0].rows, A[0].rows
    T = mp.zeros(m * n)
    for i in range(m):
        for j in range(m):
            T[n * i : n * (i + 1), n * j : n * (j + 1)] = sum(
                c[i, j] * a for c, a in zip(C, A)
            )
    vals = mp.eigsy(T, eigvals_only=True)
    return max(abs(x) for x in vals)


def trial(D, q, x, digits=None, steps=None):
    import mpmath as mp

    k, c, items = first_missed(D, q)
    if k >= 45:
        raise ValueError("need terms beyond the reference table")
    if digits is None:
        digits = int((k + 6) * (-mp.log10(float(x)) + 1.5)) + 20
    with mp.workdps(digits):

        def cv(t):
            return mp.mpf(t.numerator) / t.denominator

        z = pressure(q, 46)
        q, x = cv(q), cv(x)
        r = mp.sqrt(1 - q * q)
        A = [mp.eye(1), mp.zeros(1)]
        for i in range(steps or k + 5):
            C = update(A, q, r, x, mp)
            S = perron(C, k + 6, mp)
            v, V = mp.eigsy(S)
            V = V[:, max(0, S.rows - D) :]
            A = [V.T * a * V for a in C]
            A = [a / mp.norm(A[0]) for a in A]
        E = mixed_norm(A, A, mp)
        B = mixed_norm(update(A, q, r, x, mp), A, mp)
        val = mp.log(B / E)
        g = mp.fsum(cv(a) * x**i for i, a in enumerate(z))
        tail = x**47 / (47 * (1 - x))
        expected = cv(c) * x**k
        return {
            "D": D,
            "X": mp.nstr(x, 5),
            "power": k,
            "dps": digits,
            "ratio": mp.nstr((g - val) / expected, 15),
            "series_tail_divided_by_leading": mp.nstr(tail / expected, 3),
        }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to keep coefficient checks enabled")
    from argparse import ArgumentParser

    p = ArgumentParser()
    p.add_argument("--max-D", type=int, default=9)
    p.add_argument("--x", type=F, nargs="*")
    p.add_argument("--q", type=F, default=F(3, 5))
    args = p.parse_args()
    for q, r in [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(20, 29), F(21, 29))]:
        ref = pressure(q, 5)
        approx = scalar(q, r)
        assert ref[:4] == approx[:4]
        assert ref[4] - approx[4] == first_missed(1, q)[1]
    print("scalar exact checks passed")
    for D in range(1, args.max_D + 1):
        k, c, items = first_missed(D, args.q)
        print("D", D, "power", k, "terms", items, "coefficient", float(c), flush=True)
        for x in args.x or ():
            print(trial(D, args.q, x), flush=True)
