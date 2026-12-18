"""Asymmetric cold and hot orders on one spectral curve."""

import json
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
from two_temperatures import high_coefficient, physical, rough_log
from thermal_schur import local_jets
from schur_fixed import fixed_interval


@lru_cache(None)
def rows(name):
    return json.loads(
        (Path(__file__).resolve().parents[1] / "data" / name).read_text("utf8")
    )["rows"]


@lru_cache(None)
def cold(n):
    g = rows("axis17.json")
    if not 0 < n < len(g):
        raise ValueError("use 1..17")
    return {
        (a, d): F(v, a) for d in range(2, n + 1) for a, v in enumerate(g[d]) if a and v
    }


@lru_cache(None)
def hot(n):
    field = rows("pressure46.json")
    if not 0 < n < len(field):
        raise ValueError("use 1..46")
    # h[k,j] multiplies (Y-1)^k (X/(1+X)^2)^j.
    h = {}
    for k in range(1, n + 1):
        for a in range(1, k + 1):
            val = F(sum(c * comb(d, k) for d, c in enumerate(field[a])), a)
            h[k, a] = val - high_coefficient(h, k, a)
    return h


@lru_cache(None)
def jets(b, m, n):
    if not b:
        raise ValueError("at b=0 use the direct field series")
    g = cold(m)
    h = hot(n)
    return (
        local_jets(b, m, False, supplied=(g, None, None)),
        local_jets(b, n, True, supplied=(None, None, h)),
    )


def box(b, w, m, n, bits=125):
    b, w = F(b), F(w)
    Y, _ = physical(b, w)
    c, h = jets(b, m, n)

    def run(j):
        return fixed_interval([(c[0], c[j]), (h[0], h[j])], w, bits)

    M = run(1)
    R = run(2)

    def pressure(x, i):
        v = (1 - w * w) ** 2 * x * x / (Y * w * w)
        u = 1 << bits
        rounded = F((v * u) // 1 + i, u)
        return rough_log(rounded or v, bits)[i] / 2

    # Bounds are for the physical pressure, including 2K+H.
    P = (pressure(R[0], 0), pressure(R[1], 1))
    err = ((w + b) / (1 + w * b)) ** (m + 1) * ((w - b) / (1 - w * b)) ** (n + 1)
    return P, M, err


def crosscheck():
    from two_temperatures import data
    from thermal_schur import bound

    for m in (3, 5, 7):
        g, field, h = data(m)
        assert all(cold(m).get(k, 0) == g.get(k, 0) for k in set(g) | set(cold(m)))
        assert h == hot(m)
        for b in (F(1, 3), -F(1, 3)):
            w = F(2, 3)
            M, R = bound(b, w, m)
            _, v, err = box(b, w, m, m)
            assert v[0] <= M[0] <= M[1] <= v[1]
            assert M[1] / M[0] <= ((1 + err) / (1 - err)) ** 2
            assert R[1] / R[0] <= ((1 + err) / (1 - err)) ** 2


def print_box(b, w, m, n):
    Y, _ = physical(b, w)
    p, r, err = box(b, w, m, n)
    print("b,w,Y", b, w, Y, "orders", m, n, "factor", float(err), flush=True)
    for name, (a, d) in [("p", p), ("M", r)]:
        u = 10**23
        print(
            name,
            "x 10^23 between",
            a * u // 1,
            -((-d * u) // 1),
            "width",
            float(d - a),
            flush=True,
        )


if __name__ == "__main__":
    from argparse import ArgumentParser

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--b", type=F, default=F(1, 3))
    pa.add_argument("--w", type=F, default=F(4, 5))
    pa.add_argument("--cold", type=int, default=10)
    pa.add_argument("--hot", type=int, default=20)
    pa.add_argument("--check", action="store_true")
    args = pa.parse_args()
    if args.check:
        crosscheck()
    print_box(args.b, args.w, args.cold, args.hot)
