"""Recovery from finite square data by eliminating the two boundary sources.
Finite-field tests; the proof itself is over characteristic zero.
Inputs contain the polynomials j*[X^j]P_v in Y, obtained by box_strips.py.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import json

from box_pressure import spatial
from pair_front import front


def limit(m, leading=True):
    if type(m) is not int or m < 2:
        raise ValueError("width >=2 required")
    return (15 * m - 5) // 4 + int(leading)


def inset_limit(m, leading=True):
    N = limit(m, leading)
    return max(min(N + 4 * r, 4 * (m - r) - 2 + int(leading)) for r in range(m))


def evaluate(row, y, p):
    z = 0
    for c in row[::-1]:
        z = (z * y + c) % p
    return z


def input_polys(path, m, N):
    a = json.loads(Path(path).read_text("utf8"))
    if a["m"] < m or a["D"] < N:
        raise ValueError("insufficient series")
    return {
        (i, j): a["coeff"][f"{i},{j}"][: N + 1]
        for i in range(1, m + 1)
        for j in range(i + 1)
    }


def reduce_fraction(x, p):
    return (x.numerator * pow(x.denominator, -1, p)) % p


def add_prod(tab, x, y, a):
    for k, c in spatial(x, y):
        tab[k] = tab.get(k, 0) + c * a


def base_series(m, N, cyl, Y, p, leading, extra=()):
    """Reference completion with boundary source zero and corner set to zero."""
    M = (m, m)
    if extra and not leading:
        raise ValueError("extra layers require the leading layer")
    levels = int(leading) + len(extra)

    def target(d, v):
        k = d - 2 * sum(v) + 1
        if 1 <= k <= len(extra):
            return extra[k - 1][v] % p
        return (
            reduce_fraction(front(*v, Y), p) if leading and d == 2 * sum(v) - 1 else 0
        )

    W = [{}]
    phi = [{(0, 0): 1}]
    Pc = [0]
    errors = {}
    for d in range(1, N + 1):
        u = pow(d, -1, p)
        S = {}
        for i in range(1, d):
            for x, c in W[i].items():
                for y, t in phi[d - i].items():
                    add_prod(S, x, y, (i * c * t) % p)
        S = {x: (c * u) % p for x, c in S.items()}
        val = (cyl[M][d] * u - S.get(M, 0) + target(d, M)) % p
        if d < 2 * m and S.get(M, 0):
            raise ArithmeticError("incorrect low order input")
        Pc.append(val)
        b = {x: (val - row[d] * u) % p for x, row in cyl.items()}
        z = {x: (c + S.get(x, 0)) % p for x, c in b.items()}
        z[0, 0] = S.get((0, 0), 0)
        for x, c in S.items():
            if x[0] > m:
                b[x] = -c % p
        for k in range(levels):
            if (d + 1 - k) % 2:
                continue
            L = (d + 1 - k) // 2
            for a in range(max(L // 2 + (L % 2), m + 1), L + 1):
                x = (a, L - a)
                z[x] = target(d, x)
                b[x] = (z[x] - S.get(x, 0)) % p
        for x in cyl:
            if d <= 2 * sum(x) - 2 + levels:
                rem = (target(d, x) - z[x]) % p
                if d < 2 * m and rem:
                    raise ArithmeticError(("incorrect low order", x, d))
                if d >= 2 * m and x != M:
                    errors[d, x] = rem
        phi.append({x: c for x, c in z.items() if c})
        W.append({x: c for x, c in b.items() if c})
    return Pc, phi, errors


def boundary_columns(m, N, phi, errors, p, leading, all_rows=False):
    """Linear response. Exterior degrees beyond the last tilt cannot feed the corner."""
    M = (m, m)
    stop = (N - 2 + int(leading)) // 2 if all_rows else N - 2 * m
    start = 2 * m + 1 + int(leading)
    unknown = [
        (t, j)
        for t in range(int(leading), stop - m + 1)
        for j in range(t + 1 - int(leading))
    ]
    rows = [(d, x) for d, x in errors if d - sum(x) <= stop]
    equations = {k: [] for k in rows}
    picked = [[] for _ in range(N + 1)]
    for d, x in rows:
        picked[d].append(x)
    used = [i for i in range(1, N + 1) if phi[i]]
    correction = [[] for d in range(N + 1)]
    for t, j in unknown:
        initial = 2 * m + 1 + j + t
        assert start <= initial <= N
        H = [{} for d in range(N + 1)]
        H[initial][m + 1, j] = 1
        coeff = [0] * (N + 1)
        for d in range(initial + 1, N + 1):
            S = {}
            for i in used:
                if i > d - initial:
                    break
                for x, c in phi[i].items():
                    for y, h in H[d - i].items():
                        add_prod(S, x, y, c * h)
            s = S.get(M, 0) % p
            coeff[d] = (-s) % p
            # Fixed-pressure response inside Q, plus one common scalar.
            if s:
                for a in range(1, m + 1):
                    for b in range(max(0, d - stop - a), a + 1):
                        H[d][a, b] = coeff[d]
            for x, c in S.items():
                if x[0] > m and d - sum(x) <= stop and c % p:
                    H[d][x] = -c % p
            for x in picked[d]:
                equations[d, x].append((S.get(x, 0) - s) % p)
        for k, line in equations.items():
            if k[0] <= initial:
                line.append(0)
        for d in range(N + 1):
            correction[d].append(coeff[d])
    return unknown, equations, correction


def echelon(n, lines, p):
    basis = {}

    def eliminate(row):
        for i in range(n):
            c = row[i] % p
            if not c:
                continue
            if i not in basis:
                return i, row
            row = [(a - c * b) % p for a, b in zip(row, basis[i])]
        return None, row

    for line in lines:
        if len(line) != n + 1:
            raise ArithmeticError("row length mismatch")
        i, u = eliminate(line)
        if i is None:
            if u[-1] % p:
                raise ArithmeticError("inconsistent data")
        else:
            t = pow(u[i], -1, p)
            basis[i] = [(c * t) % p for c in u]
    return basis, eliminate


def recover(m, N, polys, Y, p=1000000007, leading=True, all_rows=False, extra=()):
    levels = int(leading) + len(extra)
    if not (
        m >= 2 and 2 * m <= N <= 4 * m - 2 + levels and p > N and Y % p not in (0, 1)
    ):
        raise ValueError("bounds or degenerate parameter")
    cyl = {
        v: [evaluate(row, Y, p) for row in r]
        for v, r in polys.items()
        if 1 <= v[0] <= m
    }
    base, phi, errors = base_series(m, N, cyl, Y, p, leading, extra)
    V, E, C = boundary_columns(m, N, phi, errors, p, levels, all_rows)
    B, reduce_row = echelon(len(V), (line + [errors[k]] for k, line in E.items()), p)
    answer = [0]
    for d in range(1, N + 1):
        free, row = reduce_row(C[d] + [(-base[d]) % p])
        answer.append(None if free is not None else (-d * row[-1]) % p)
    return answer, (len(V), len(E), len(B))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("m", type=int)
    ap.add_argument("source", type=Path)
    ap.add_argument("--order", type=int)
    ap.add_argument("--prime", type=int, default=1000000007)
    ap.add_argument("--y", type=F, default=F(1, 4))
    ap.add_argument("--without-leading", action="store_true")
    ap.add_argument("--all-rows", action="store_true")
    ap.add_argument("--check", type=Path)
    a = ap.parse_args()
    m, p, lead = a.m, a.prime, not a.without_leading
    y = reduce_fraction(a.y, p)
    bound = (inset_limit if a.all_rows else limit)(m, lead)
    N = a.order or bound
    t = perf_counter()
    ans, stats = recover(m, N, input_polys(a.source, m, N), y, p, lead, a.all_rows)
    print("m, formal bound, unknowns, equations, rank", m, bound, *stats)
    print("last entries", list(enumerate(ans))[-5:])
    print("undetermined degrees", [j for j, x in enumerate(ans) if x is None])
    print("elapsed", round(perf_counter() - t, 3), flush=True)
    if a.check:
        table = json.loads(a.check.read_text("utf8"))["rows"]
        diff = [
            j
            for j, x in enumerate(ans)
            if x is not None and x != evaluate(table[j], y, p)
        ]
        print("different degrees", diff)
        if diff:
            raise ArithmeticError("reference mismatches")
