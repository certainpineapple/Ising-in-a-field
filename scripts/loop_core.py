"""Directional coefficients of the infinite-lattice loop correction."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from axis_poles import inverse_batch, gcdpoly, times, value
from axis_recurrence import cyclo, primes, vandermonde
from axis_walk import residue

P = 1000003
TABLE = Path(__file__).resolve().parents[1] / "data" / "loop9.json"


def pairgate(v, i, c, p):
    m = 1 << i
    A = v.reshape(-1, 4, m, v.shape[-1])
    a, b, d, e = A[:, 0], A[:, 1], A[:, 2], A[:, 3]
    l = (d + c * e) % p
    return np.stack([e, l, (b + c * e) % p, (a + c * (b + l)) % p], axis=1).reshape(
        v.shape
    )


def directional(n, r, c, p=P):
    """All coefficients at once, C diagonals c and squared skewness w=c*c."""
    r = np.asarray(r, dtype=np.int64) % p
    c = np.asarray(c, dtype=np.int64) % p
    if p <= 2 * n or n < 2 or r.ndim != 1 or c.ndim > 1 or c.size not in (1, r.size):
        raise ValueError("sample shape or degree")
    if n * p * p >= 2**61 or np.any(r == 0):
        raise ValueError("arithmetic capacity or zero point")

    def strip(m):
        size = 1 << m
        powers = np.ones((m + 1, len(r)), dtype=np.int64)
        for i in range(m):
            powers[i + 1] = powers[i] * r % p
        if np.any(powers[1:] == 1):
            raise ValueError("resonant sample")
        divs = inverse_batch((1 - powers) % p, p)
        k = [i.bit_count() for i in range(size)]
        h = powers[k]
        div = divs[k]
        v = np.zeros_like(h)
        v[0] = 1
        states = [v]
        prev = [v] * (m - 1)
        lam, log = [0], [0]
        for j in range(1, n + 1):
            u = np.zeros_like(h)
            fresh = []
            for i in range(m - 1):
                fresh.append(u)
                u = (u + pairgate(prev[i], i, c, p)) % p
            lam.append(u[0])
            log.append((j * u[0] - sum(log[k] * lam[j - k] for k in range(1, j))) % p)
            if j == n:
                break
            v = (
                ((h * u - sum(lam[j - k] * states[k] for k in range(1, j))) % p)
                * div
                % p
            )
            states.append(v)
            prev = [(v + t) % p for t in fresh]
        return log

    u, v = strip(n), strip(n - 1)
    return [[0] * len(r)] + [
        ((u[i] - v[i]) * pow(i, -1, p) % p).tolist() for i in range(1, n + 1)
    ]


def orders(b):
    return {k: b - 2 * max(1, k - 1) + 1 for k in range(1, b // 2 + 2)}


def den(b, p=None):
    z = [1]
    for k, u in orders(b).items():
        for _ in range(u):
            if p:
                z = times(z, cyclo(k), p)
            else:
                d = [0] * (len(z) + len(cyclo(k)) - 1)
                for i, x in enumerate(z):
                    for j, y in enumerate(cyclo(k)):
                        d[i + j] += x * y
                z = d
    return z


def height(b):
    D = den(b)

    # Generalized loop at a degree-four site.
    def inside(x, y):
        return x * x + y * y + 4 * x * y + 2 * x * y * (x + y) + 2 * x * x * y * y < 1

    def cap(x, y):
        return (
            2
            * b
            * sum(abs(a) * x ** (2 * i) for i, a in enumerate(D))
            / (x ** (2 * (len(D) - 1)) * y ** (2 * b))
        )

    return int(
        min(
            cap(F(i, 32), F(j, 32))
            for i, j in [(8, 8), (12, 7), (16, 5), (20, 3), (22, 2), (24, 2), (27, 1)]
            if inside(F(i, 32), F(j, 32))
        )
    )


def grid(n, p, extra=0):
    xs = []
    for x in range(2, p):
        if all(pow(x, k, p) != 1 for k in range(1, n + 1)):
            xs.append(x)
            if len(xs) == len(den(n)) + extra:
                return xs
    raise ArithmeticError("larger prime needed")


def reconstruct(n, p, batch=64):
    """All 2 <= b <= n from a single grid."""
    xs = grid(n, p)
    if max(len(xs), n) * p * p >= 2**61 or 2 * n >= p:
        raise ValueError("arithmetic capacity")
    cs = list(range(n - 1))
    _, ix = vandermonde(xs, p)
    _, iw = vandermonde([c * c for c in cs], p)
    x = np.repeat(np.array(xs, dtype=np.int64), len(cs))
    c = np.tile(np.array(cs, dtype=np.int64), len(xs))
    vals = np.empty((n + 1, len(x)), dtype=np.int64)
    for i in range(0, len(x), batch):
        sl = slice(i, i + batch)
        vals[:, sl] = directional(n, x[sl], c[sl], p)
    ret = {}
    for b in range(2, n + 1):
        D = den(b, p)
        s = np.array([value(D, x, p) for x in xs], np.int64)[:, None]
        f = vals[b].reshape(len(xs), len(cs)) * s % p * b % p
        N = ix @ f % p @ iw.T % p
        if np.any(N[len(D) :]) or np.any(N[:, b - 1 :]):
            raise ArithmeticError(("support", b))
        ret[b] = N[: len(D), : b - 1]
    return ret


def generate(n, batch=64, report=False):
    if batch < 1 or n < 2:
        raise ValueError("positive batch size and order at least two required")
    cap = max(height(b) for b in range(2, n + 1))
    nums = {b: np.zeros((len(den(b)), b - 1), dtype=object) for b in range(2, n + 1)}
    M = 1
    mods = []
    for p in primes():
        for b, H in reconstruct(n, p, batch).items():
            N = nums[b]
            N += M * ((H.astype(object) - N) * pow(M, -1, p) % p)
        M *= p
        mods.append(p)
        if report:
            print("CRT", p, M.bit_length(), (2 * cap).bit_length(), flush=True)
        if M > 2 * cap:
            break
    if M <= 2 * cap:
        raise ArithmeticError("CRT product")
    out = {
        "n": n,
        "primes": mods,
        "formula": "b*[s^b]L(r,s,w)=sum(N[i,j]*r^i*w^j)/D(r)",
        "rows": [],
    }
    for b, N in nums.items():
        N[N > M // 2] -= M
        nonzero = [[i, j, x] for (i, j), x in np.ndenumerate(N) if x]
        if max(abs(x) for _, _, x in nonzero) > height(b):
            raise ArithmeticError("height")
        out["rows"].append({"b": b, "D": den(b), "N": nonzero})
    return out


def read(path=TABLE):
    return {
        a["b"]: (a["N"], a["D"])
        for a in json.loads(Path(path).read_text("ascii"))["rows"]
    }


def droplet(k, n, w):
    """Sum of k-particle XXZ returns modulo simultaneous lattice translations."""
    init = tuple(range(k))
    f = {init: 1}
    ans = [1]
    for _ in range(n):
        g = defaultdict(int)
        for A, v in f.items():
            g[A] += w * v * sum(a + 1 == b for a, b in zip(A, A[1:]))
            for i, a in enumerate(A):
                for h in (-1, 1):
                    if a + h in A:
                        continue
                    B = A[:i] + (a + h,) + A[i + 1 :]
                    g[tuple(x - B[0] for x in B)] += v
        f = g
        ans.append(f[init])
    return ans


def check(table, p=65521, g=17):
    if not __debug__:
        raise ValueError("run verification without -O")
    n = max(table)
    xs = grid(n, p, extra=5)[-5:]
    cs = [2, 3, 7, 13, 31]
    vals = directional(n, xs, cs, p)
    tests = 0
    for b, (N, D) in table.items():
        assert D == den(b)
        assert all(i >= j + 2 and 0 <= j <= b - 2 and i < len(D) for i, j, _ in N)
        degrees = orders(b)
        for x, c, u in zip(xs, cs, vals[b]):
            w = c * c
            f = [0] * len(D)
            for i, j, v in N:
                f[i] = (f[i] + v * pow(w, j, p)) % p
            assert value(f, x, p) == b * u * value(D, x, p) % p
            if c == 3:
                assert len(gcdpoly(den(b, p), f, p)) == 1, (b, "gcd")
            for k, e in degrees.items():
                if k <= 2:
                    continue
                assert (p - 1) % k == 0
                rho = pow(g, (p - 1) // k, p)
                assert all(pow(rho, i, p) != 1 for i in range(1, k))
                expect = (
                    pow(w, k - 2, p)
                    * pow(1 - rho, 2 * k, p)
                    * pow(k, -4, p)
                    * droplet(k, e - 1, w)[-1]
                )
                got = residue((f, D), rho, k, e, p)
                assert got == b * expect % p, (b, k, c, got, b * expect % p)
                tests += 1
    return tests


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--generate", type=int)
    cli.add_argument("--table", type=Path, default=TABLE)
    cli.add_argument(
        "--check",
        action="store_true",
        help="regenerate and compare the complete stored table",
    )
    cli.add_argument("--batch", type=int, default=64)
    a = cli.parse_args()
    if a.generate is not None:
        if a.table.resolve() == TABLE:
            cli.error("specify a separate --table output file")
        obj = generate(a.generate, a.batch, True)
        a.table.write_text(
            json.dumps(obj, separators=(",", ":")) + "\n",
            encoding="ascii",
            newline="\n",
        )
    if a.check:
        ref = json.loads(a.table.read_text(encoding="ascii"))
        if generate(ref["n"], a.batch, True) != ref:
            raise ArithmeticError("regeneration")
        print("regenerated all rows")
    tbl = read(a.table)
    print("b degree nonzero max_abs", flush=True)
    for b, (N, D) in tbl.items():
        print(b, len(D) - 1, len(N), max(abs(x) for _, _, x in N))
    print("XXZ checks", check(tbl))
