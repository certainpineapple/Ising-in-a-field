"""Finite-field checks of the two-length pencil for the diagonal Ising transfer.
Use only the Python standard library. The full small transfers in this file are
used to check the compressed endpoint determinants.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json

P = 1000003


def residue(v):
    f = F(v)
    return (f.numerator * pow(f.denominator, -1, P)) % P


def make(n, Y1, Y2, periodic):
    if n < 1:
        raise ValueError("positive width required")

    def shift(x):
        return (x >> 1) | (((x & 1) << (n - 1)) if periodic else 0)

    orbits = []
    used = set()
    for d in range(n + 1):
        for tup in combinations(range(n), d):
            a = sum(1 << i for i in tup)
            if a in used:
                continue
            orb = [a]
            if periodic:
                t = shift(a)
                while t != a:
                    orb.append(t)
                    t = shift(t)
            used.update(orb)
            orbits.append(orb)
    w1, w2 = ([pow(residue(y), d, P) for d in range(n + 1)] for y in (Y1, Y2))
    W = [
        [
            sum(w1[(y & ~x).bit_count()] * w2[(y & ~shift(x)).bit_count()] for y in orb)
            % P
            for orb in orbits
        ]
        for x in (a[0] for a in orbits)
    ]
    return W, [a[0].bit_count() for a in orbits]


def matvec(W, a):
    return [sum(x * y for x, y in zip(row, a)) % P for row in W]


def scalar_root(W, d, D):
    """Direct eigenvector recursion on the entire finite state space."""
    L = [1]
    v = [[1] * len(W)]
    for j in range(1, D + 1):
        rhs = matvec(W, [v[j - w][i] if 1 <= w <= j else 0 for i, w in enumerate(d)])
        L.append(rhs[0])
        v.append(
            [
                (x - sum(L[t] * v[j - t][i] for t in range(1, j + 1))) % P
                for i, x in enumerate(rhs)
            ]
        )
    return L


def powers(W, d, k, s):
    """Columns of T^s, T^(s+1) for the first k endpoint labels."""
    size = len(W)
    data = [[[int(i == z)] for i in range(size)] for z in range(k)]
    out = []
    cols = list(zip(*W))
    for step in range(1, s + 2):
        nxt = []
        l = step * max(d) + 1
        for z in range(k):
            new = [[0] * l for i in range(size)]
            for j, col in enumerate(cols):
                row = data[z][j]
                if not any(row):
                    continue
                h = d[j]
                for i, w in enumerate(col):
                    if w:
                        a = new[i]
                        for t, b in enumerate(row):
                            a[t + h] += w * b
            nxt.append([[b % P for b in a] for a in new])
        data = nxt
        if step >= s:
            out.append([[data[z][i] for z in range(k)] for i in range(k)])
    return out


def prod(a, b, L):
    u = [0] * L
    for i, x in enumerate(a[:L]):
        if x:
            for j, y in enumerate(b[: L - i]):
                u[i + j] += x * y
    return [x % P for x in u]


def div_unit(a, b):
    c = []
    p = pow(b[0], -1, P)
    for j, x in enumerate(a):
        c.append((x - sum(b[i] * c[j - i] for i in range(1, j + 1))) * p % P)
    return c


def det_trunc(A, L):
    """Destructive elimination over F_P[[X]] modulo X^L, minimum-order pivots."""
    k = len(A)
    z = [1] + [0] * (L - 1)
    for j in range(k):
        v, i = min(
            (next((l for l, t in enumerate(A[i][j]) if t), L), i) for i in range(j, k)
        )
        if v == L:
            return [0] * L
        if i != j:
            A[i], A[j] = A[j], A[i]
            z = [(-x) % P for x in z]
        z = prod(z, A[j][j], L)
        for h in range(j + 1, k):
            a = div_unit(A[h][j][v:], A[j][j][v:])
            # The omitted quotient starts at X^(L-v). For the determinant
            # the pivot already supplies v orders. Row operations with this
            # polynomial zero out the pivot column modulo X^L exactly.
            for u in range(j + 1, k):
                tmp = prod(a, A[j][u], L)
                A[h][u] = [(x - y) % P for x, y in zip(A[h][u], tmp)]
    return z


def graded_det(A, k, d, s, E):
    """Eliminate one whole level at a time. No pivot at Lambda=0 or 1."""
    L = s * d[k - 1] + E + 1
    z = [1] + [0] * E
    for j in range(k):
        if j and d[j] != d[j - 1]:
            for row in A[j:]:
                for t in range(j, k):
                    if any(row[t][:s]):
                        raise ArithmeticError("graded pivot order")
                    row[t] = row[t][s:]
            L -= s
        i = next((i for i in range(j, k) if d[i] == d[j] and A[i][j][0]), None)
        if i is None:
            raise ArithmeticError("singular level")
        if i != j:
            A[i], A[j] = A[j], A[i]
            z = [-x for x in z]
        z = prod(z, A[j][j], E + 1)
        for h in range(j + 1, k):
            a = div_unit(A[h][j], A[j][j])
            for u in range(j + 1, k):
                tmp = prod(a, A[j][u], L)
                A[h][u] = [(x - y) % P for x, y in zip(A[h][u], tmp)]
    return z


def normalized(A, B, s, d, E, graded=False):
    k = len(A)
    cut = s * sum(d[:k])
    L = (s * d[k - 1] if graded else cut) + E + 1

    def entry(a, b, z):
        return [
            ((b[i] if i < len(b) else 0) - z * (a[i] if i < len(a) else 0)) % P
            for i in range(L)
        ]

    coeff = [[0] * (E + 1) for _ in range(k + 1)]
    for u in range(1, k + 2):
        M = [[entry(a, b, 1 + u) for a, b in zip(x, y)] for x, y in zip(A, B)]
        if graded:
            val = graded_det(M, k, d, s, E)
        else:
            val = det_trunc(M, L)
            if any(val[:cut]):
                raise ArithmeticError("missing common power")
            val = val[cut:]
        a = [1]
        den = 1
        for v in range(1, k + 2):
            if v == u:
                continue
            a = prod(a, [-v, 1], len(a) + 1)
            den = den * (u - v) % P
        for i, x in enumerate(a):
            q = x * pow(den, -1, P) % P
            coeff[i] = [(y + q * t) % P for y, t in zip(coeff[i], val)]
    return coeff


def hensel(coeff):
    E = len(coeff[0]) - 1
    slope = coeff[1][0]
    if not slope or coeff[0][0]:
        raise ArithmeticError("no simple root at one in the chosen characteristic")
    t = [0] * (E + 1)
    for j in range(1, E + 1):
        a = [0] * (j + 1)
        for c in reversed(coeff):
            a = [(x + y) % P for x, y in zip(c, prod(a, t, j + 1))]
        t[j] = -a[j] * pow(slope, -1, P) % P
    return [1] + t[1:]


def schur(W, k, m):
    """Return det W_SS and the level-r+1 Schur complement."""
    A = [row[:m] for row in W[:m]]
    z = 1
    for j in range(k):
        i = next(i for i in range(j, k) if A[i][j])
        if i != j:
            A[i], A[j] = A[j], A[i]
            z = -z
        z = z * A[j][j] % P
        h = pow(A[j][j], -1, P)
        for i in range(j + 1, m):
            c = A[i][j] * h % P
            A[i] = [(x - c * y) % P for x, y in zip(A[i], A[j])]
    return z, [row[k:] for row in A[k:]]


def marked(L):
    return div_unit([(i * x) % P for i, x in enumerate(L)], L)


def pencil(n, r, s, Y1, Y2=None, periodic=True, graded=None):
    if Y2 is None:
        Y2 = Y1
    if not 0 <= r < n or s < 1:
        raise ValueError("require 0<=r<n and s>=1")
    E = (r + 1) * (s + 1)
    W, d = make(n, Y1, Y2, periodic)
    k = sum(i <= r for i in d)
    m = sum(i <= r + 1 for i in d)
    weight = sum(d[:k])
    det, K = schur(W, k, m)
    if not periodic:
        adj = sum(
            (i & (i >> 1)).bit_count() for i in range(1 << n) if i.bit_count() <= r
        )
        expect = (
            pow((1 - residue(Y1)) * residue(Y2), weight, P)
            * pow(residue(Y2), -adj, P)
            % P
        )
        if det != expect:
            raise ArithmeticError("open determinant")
    if not det:
        raise ArithmeticError("singular W_SS")
    v = [1] * (m - k)
    for i in range(s):
        v = matvec(K, v)
    delta = sum(x * y for x, y in zip(W[0][k:m], v)) % P
    A, B = powers(W, d, k, s)
    coeff = normalized(A, B, s, d, E, graded=not periodic if graded is None else graded)
    if coeff[1][0] != (-1) ** k * pow(det, s, P) % P:
        raise ArithmeticError("slope mismatch")
    L = hensel(coeff)
    check = scalar_root(W, d, E)
    if L[:-1] != check[:-1] or (check[E] - L[E]) % P != delta:
        raise ArithmeticError(("first omitted coefficient", L, check, delta))
    return dict(
        n=n,
        r=r,
        s=s,
        k=k,
        order=E - 1,
        weight=weight,
        det=det,
        defect=delta,
        approx=marked(L),
        actual=marked(check),
    )


def check_table(L, Y, file="pressure46.json"):
    rows = json.loads(Path(file).read_text("utf8"))["rows"]
    y = residue(Y)
    if len(rows) < len(L):
        raise ValueError("reference too short")
    for j, x in enumerate(L):
        if x != sum(c * pow(y, t, P) for t, c in enumerate(rows[j])) % P:
            raise ArithmeticError(("table", j, x))
    return True


def plane(n, r, s, Y1, Y2=None, periodic=True, table=None):
    a = pencil(n, r, s, Y1, Y2, periodic)
    if periodic:
        ref = [x * pow(n, -1, P) % P for x in a["actual"][: 2 * n]]
    else:
        b = pencil(n + 1, r, s, Y1, Y2, False)
        ref = [(y - x) % P for x, y in zip(a["actual"][: n + 2], b["actual"])]
    if table:
        if Y2 is not None and Y2 != Y1:
            raise ValueError("isotropic reference required")
        check_table(ref, Y1, table)
    return a, ref


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    for x in ("n", "r", "s"):
        ap.add_argument(x, type=int)
    ap.add_argument("Y1", type=F)
    ap.add_argument("--Y2", type=F)
    ap.add_argument("--open", action="store_true")
    ap.add_argument("--table")
    a = ap.parse_args()
    v, ref = plane(a.n, a.r, a.s, a.Y1, a.Y2, not a.open, a.table)
    print("mod", P, "open" if a.open else "periodic")
    print(json.dumps(v))
    print("plane through", len(ref) - 1, ref)
