"""Integer reconstruction of directional pressure: b*f_b = N_b / D_b."""

from math import comb, gcd, isqrt
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from collections import defaultdict
import json
import numpy as np
from axis_poles import strips, times


@lru_cache(None)
def cyclo(d):
    """Ascending, normalized to constant 1."""
    f = [1] + [0] * (d - 1) + [-1]
    for e in range(1, d):
        if d % e:
            continue
        g = cyclo(e)
        q = [0] * (len(f) - len(g) + 1)
        for j in range(len(q)):
            q[j] = f[j]
            for i, v in enumerate(g):
                f[i + j] -= v * q[j]
        if any(f):
            raise ArithmeticError("exact polynomial division")
        f = q
    return tuple(f)


def basis(n):
    for k in range(1, n + 1):
        for l in range(1, min(k, (n - k + 2) // 2) + 1):
            d = gcd(k, l)
            e = 2 * n - 1 if k == l == 1 else n - k - 2 * l + 3
            yield k // d, l // d, cyclo(d), e


def degrees(n):
    dx = dz = 0
    for a, b, f, e in basis(n):
        dx += a * (len(f) - 1) * e
        dz += b * (len(f) - 1) * e
    return dx, dz


def denominator(n):
    D = {(0, 0): 1}
    for a, b, f, e in basis(n):
        for _ in range(e):
            H = defaultdict(int)
            for (i, j), u in D.items():
                for k, v in enumerate(f):
                    H[i + k * a, j + k * b] += u * v
            D = {r: z for r, z in H.items() if z}
    return D


def height(n):
    _, d = degrees(n)
    return (1 << d) * 4 * n * n * comb(n * n * d * (d + 1) // 2, n)


def primes():
    for k in range(1000003, 2000003, 2):
        if all(k % i for i in range(3, isqrt(k) + 1, 2)):
            yield k


def grid(n, p, dx, dz):
    xs = list(range(2, dx + 3))
    forbidden = {}
    for l in range(1, (n + 1) // 2 + 1):
        forbidden[l] = {pow(x, -k, p) for x in xs for k in range(l, n - l + 2)}
    zs = []
    for z in range(2, p):
        if all(pow(z, l, p) not in s for l, s in forbidden.items()):
            zs.append(z)
            if len(zs) == dz + 1:
                return xs, zs
    raise ValueError("larger prime needed")


def vandermonde(xs, p):
    C = np.array(xs, dtype=np.int64)
    W = np.ones((len(xs), len(xs)), np.int64)
    for i in range(1, len(xs)):
        W[:, i] = W[:, i - 1] * C % p
    prod = [1]
    for z in xs:
        prod = times(prod, [-z, 1], p)
    V = np.empty_like(W)
    for i, z in enumerate(xs):
        v = [1] * len(xs)
        for j in reversed(range(len(xs) - 1)):
            v[j] = (prod[j + 1] + v[j + 1] * z) % p
        denom = sum(a * int(b) for a, b in zip(v, W[i])) % p
        V[:, i] = np.array(v, dtype=np.int64) * pow(denom, -1, p) % p
    return W, V


def reconstruct_mod(n, D, p, batch):
    dx, dz = degrees(n)
    if max(dx + 1, dz + 1) * p * p >= 2**62:
        raise ValueError("arithmetic capacity")
    X, Z = grid(n, p, dx, dz)
    wx, ix = vandermonde(X, p)
    wz, iz = vandermonde(Z, p)
    H = np.zeros((dx + 1, dz + 1), dtype=np.int64)
    for key, v in D.items():
        H[key] = v % p
    S = ((wx @ H) % p @ wz.T) % p
    x = np.repeat(X, len(Z))
    z = np.tile(Z, len(X))
    y = np.empty(len(x), dtype=np.int64)
    for k in range(0, len(x), batch):
        sl = slice(k, k + batch)
        y[sl] = strips(n, x[sl], z[sl], p)[n]
    N = n * S % p * y.reshape(S.shape) % p
    return ((ix @ N) % p @ iz.T) % p


def generate(n, batch=480):
    if not 1 <= n <= 14 or batch < 1:
        raise ValueError("use 1 to 14 and positive batch size")
    dx, dz = degrees(n)
    cap = height(n)
    D = denominator(n)
    N = np.zeros((dx + 1, dz + 1), dtype=object)
    M = 1
    mods = []
    for p in primes():
        new = reconstruct_mod(n, D, p, batch)
        delta = (new.astype(object) - N) * pow(M, -1, p) % p
        N += M * delta
        mods.append(p)
        M *= p
        if M > 2 * cap:
            break
    if M <= 2 * cap:
        raise ArithmeticError("insufficient CRT range")
    N[N > M // 2] -= M
    if N[0].any() or N[:, 0].any() or N[-1, -1] != -D[dx, dz]:
        raise ArithmeticError("limits")
    if max(abs(int(c)) for c in N.flat) > cap:
        raise ArithmeticError("coefficient bound")
    out = {(i, j): int(N[i, j]) for i, j in zip(*np.nonzero(N))}
    return {(int(i), int(j)): v for (i, j), v in out.items()}, D, mods


def value(poly, X, Z):
    return sum(t * X**i * Z**j for (i, j), t in poly.items())


def coefficient(n, N, D, X, a):
    """[Z^a] f_n at X via the recurrence; a nonnegative integer."""
    d = degrees(n)[1]
    v, w = [F(0)] * (d + 1), [F(0)] * (d + 1)
    for body, target in ((N, v), (D, w)):
        for (i, j), t in body.items():
            target[j] += t * F(X) ** i
    row = [F(0)] * (a + 1)
    for i in range(1, a + 1):
        row[i] = (v[i] if i <= d else 0) - sum(
            w[j] * row[i - j] for j in range(1, min(i, d) + 1)
        )
    return row[-1] / n


def encode(poly):
    return [list(k) + [v] for k, v in sorted(poly.items())]


def read(path):
    for row in json.loads(Path(path).read_text(encoding="utf8")):

        def get(name):
            return {(i, j): v for i, j, v in row[name]}

        yield row["b"], get("N"), get("D"), row["primes"]


def build(n, path=None, batch=480):
    rows = []
    for b in range(1, n + 1):
        N, D, mods = generate(b, batch)
        X, Z = F(2, 7), F(3, 11)
        if (
            value(N, X, Z) / value(D, X, Z)
            + value(N, 1 / X, 1 / Z) / value(D, 1 / X, 1 / Z)
            != -1
        ):
            raise ArithmeticError("inversion")
        print(
            b,
            "degrees",
            degrees(b),
            "terms",
            len(N),
            len(D),
            "primes",
            len(mods),
            flush=True,
        )
        rows.append(dict(b=b, N=encode(N), D=encode(D), primes=mods))
    if path:
        Path(path).write_text(
            json.dumps(rows, separators=(",", ":")) + "\n",
            encoding="utf8",
            newline="\n",
        )
    return rows


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=5)
    p.add_argument("--batch", type=int, default=480)
    p.add_argument("--save")
    p.add_argument(
        "--check",
        action="store_true",
        help="compare the generated rows with the deposited tables",
    )
    a = p.parse_args()
    if not 1 <= a.n <= (8 if a.check else 14):
        p.error("use order 1..8 for comparison or 1..14 for generation")
    data = Path(__file__).resolve().parents[1] / "data"
    if a.save and Path(a.save).resolve() in [
        data / f"axis{b}.json" for b in (6, 8, 17)
    ]:
        p.error("use a separate output file")
    rows = build(a.n, a.save, a.batch)
    if a.check:
        for b in (6, 8):
            tab = json.loads((data / f"axis{b}.json").read_text(encoding="utf8"))
            if len(tab) != b or rows[:b] != tab[: a.n]:
                raise ArithmeticError(("reconstruction", b))
        print(
            "matched both stored tables through the requested order or their final row"
        )
