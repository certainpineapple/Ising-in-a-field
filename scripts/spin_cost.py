"""Selection rules for [s^b w^j] of the loop pressure, fixed field degrees."""

from pathlib import Path
import argparse
import json
import numpy as np
from loop_core import den, orders, read, droplet, reconstruct, P
from axis_recurrence import cyclo
from axis_poles import divide, trim, times, gcdpoly


TABLE = Path(__file__).resolve().parents[1] / "data" / "loop12mod.json"


def cost(k, l):
    """Lie length for k flips and l>0 spin insertions, k=l mod 2."""
    if k < 1 or l < 1 or (k - l) % 2:
        raise ValueError("need same positive parity")
    a, t = divmod((k + l - 2) // 2, l)
    return 1 - l + l * a * (a + 1) + 2 * (a + 1) * t


def cap(k, l):
    if k < 1 or l < 1:
        raise ValueError("positive k,l")
    a = max(0, (k - 2 + l) // (2 * l))
    return 1 + (a + 1) * (k - 2) - a * a * l


def frequency(q, j):
    """First possible b at primitive q-th root for auxiliary degree j."""
    if q < 3 or j < 0:
        raise ValueError("q>=3,j>=0")
    if j == 0 or (q % 2 == 0 and j == 1):
        return None
    if j >= q - 2:
        return 2 * (q - 1)
    return 2 * cost(q, j) if (q - j) % 2 == 0 else cost(q, j - 1) + cost(q, j + 1)


def order(b, j, q, refine=True):
    if b < 2 or not 0 <= j <= b - 2 or q < 1:
        raise ValueError("bad index")
    if j == 0 and b % 2:
        return 0
    if q <= 2:
        return b - 1
    if j > b - q:
        return 0
    n = frequency(q, j)
    if n is None or b < n:
        return 0
    e = b - n + 1
    if refine:
        if j >= q - 2:
            moves = b - q - j
            if moves % 2 and (q % 2 == 0 or moves < q):
                return e - 1
        else:
            moves = b - n
            if moves % 2 and (q % 2 == 0 or moves < q):
                return e - 1
    return e


def degree(b, j):
    return sum(order(b, j, q) * (len(cyclo(q)) - 1) for q in orders(b))


def check_table():
    for q in range(3, 23):
        for j in range(1, 23):
            L = [
                (u, cost(k, u))
                for k in (q, 2 * q)
                for u in range(1, 2 * j)
                if (k - u) % 2 == 0
            ]
            a = min((x + y for i, x in L for h, y in L if i + h <= 2 * j), default=None)
            assert a == frequency(q, j), (q, j, a, frequency(q, j))
        for l in range(q % 2 or 2, 35, 2):
            assert cost(q, l) == cap(q, l)
    return True


def to_mod(rows, p):
    out = {}
    for b, (N, D) in rows.items():
        assert D == den(b)
        H = np.zeros((len(D), b - 1), dtype=np.int64)
        for i, j, v in N:
            H[i, j] = v % p
        out[b] = H
    return out


def parts(table, p=P):
    for b, M in sorted(table.items()):
        d = den(b, p)
        for j in range(b - 1):
            f = trim(M[:, j].tolist())
            g = gcdpoly(d, f, p)
            actual = orders(b)
            for k in actual:
                for _ in range(actual[k]):
                    q, z = divide(g, cyclo(k), p)
                    if z:
                        break
                    actual[k] -= 1
                    g = q
            yield b, j, actual


def residue_one(M, q, b, p=P):
    """Compare in F_p[r]/C_q, including all primitive roots at once."""
    h = (q - 1) // 2
    m = 2 * h * (h + 1)
    n = b - m
    e = n + 1
    d = orders(b)[q]
    assert d >= e >= 1
    f, D = trim(M[:, 1].tolist()), den(b, p)
    for _ in range(d - e):
        f, rem = divide(f, cyclo(q), p)
        assert not rem
    for _ in range(d):
        D, rem = divide(D, cyclo(q), p)
        assert not rem
    Q, R = divide([1] + [0] * (q - 1) + [-1], cyclo(q), p)
    assert not R
    lhs = f
    for _ in range(e):
        lhs = times(lhs, Q, p)
    for _ in range(m):
        lhs = times(lhs, [1, 0, -1], p)
    lhs = times(lhs, [1, 2, 1], p)
    rhs = times(D, [0] * m + [1, -2, 1], p)
    rhs = [v * b * 4 ** (h - 1) * droplet(q, n, 0)[-1] % p for v in rhs]
    return divide(lhs, cyclo(q), p)[1] == divide(rhs, cyclo(q), p)[1]


def validate(table, p=P, report=False):
    checks = exact = res = 0
    gaps = []
    for b, j, actual in parts(table, p):
        for q, got in actual.items():
            if q < 3:
                continue
            checks += 1
            limit = order(b, j, q)
            if got > limit:
                raise ArithmeticError((b, j, q, "observed", got, "bound", limit))
            if got == limit:
                exact += 1
            else:
                gaps.append((b, j, q, got, limit))
            if j == 1 and q % 2 and b >= (q * q - 1) // 2:
                assert residue_one(table[b], q, b, p), (q, b)
                res += 1
    if report:
        print(
            "pole checks",
            checks,
            "equal",
            exact,
            "residue checks",
            res,
            "loose bounds",
            gaps[:22],
        )
    return checks, exact, res


def lie_search(m, limit):
    """BFS on all local I,F,Z strings of length m. F denotes X or Y."""
    n = 3**m
    z = np.arange(n, dtype=np.int64)
    flips = np.zeros_like(z)
    for p in range(m):
        flips += (z // 3**p % 3) == 1
    spin = []
    bond = []

    def edge(g, h, dest):
        dest.append((g, h))
        dest.append((h, g))

    for k in range(m):
        v = 3**k
        u = z[(z // v % 3) == 1]
        edge(u, u + v, spin)
        if k < m - 1:
            for l, r in ((1, 5), (3, 7), (2, 4), (6, 4)):
                u = z[(z // v % 9) == l]
                edge(u, u + (r - l) * v, bond)
    dist = np.full(n, 10000, dtype=np.int32)
    dist[[2 * 3**k for k in range(m)]] = 0

    def relax(c):
        while True:
            prev = c.copy()
            for l, r in bond:
                c[r] = np.minimum(c[r], c[l] + 1)
            if np.all(prev == c):
                return c

    checks = 0
    for j in range(limit + 1):
        if j:
            v = np.full_like(dist, 10000)
            for l, r in spin:
                v[r] = np.minimum(v[r], dist[l])
            dist = v
        dist = relax(dist)
        for k in range(3, m + 1):
            if j and (k - j) % 2 == 0:
                actual = int(dist[flips == k].min())
                assert actual == cost(k, j), (m, k, j, actual, cost(k, j))
                checks += 1
    return checks


def export(tab, p=P, path="loop12mod.json"):
    out = {"prime": p, "n": max(tab), "rows": []}
    for b, M in sorted(tab.items()):
        out["rows"].append(
            dict(b=b, N=[[i, j, int(v)] for (i, j), v in np.ndenumerate(M) if v])
        )
    Path(path).write_bytes(
        (json.dumps(out, separators=(",", ":")) + "\n").encode("ascii")
    )


def load_mod(path=TABLE, prime=P):
    d = json.loads(Path(path).read_text("ascii"))
    assert d["prime"] == prime and [a["b"] for a in d["rows"]] == list(
        range(2, d["n"] + 1)
    )
    return to_mod({a["b"]: (a["N"], den(a["b"])) for a in d["rows"]}, d["prime"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--build", type=int)
    cli.add_argument("--out", type=Path, default=Path("build") / "loop12mod.json")
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--lie", type=int)
    args = cli.parse_args()
    if args.check and not args.build:
        cli.error("--check requires --build 12")
    if args.build:
        args.out.parent.mkdir(exist_ok=True, parents=True)
        if args.check and args.out.resolve() == TABLE.resolve():
            cli.error("comparison requires a different path")
        export(reconstruct(args.build, P, batch=56), path=args.out)
        if args.check:
            assert TABLE.read_bytes() == args.out.read_bytes()
            print("reconstructed table matches")
    if args.lie:
        print("minimal Lie lengths matched", lie_search(args.lie, args.lie))
    check_table()
    table = load_mod(args.out if args.build else TABLE)
    for b, M in to_mod(read(), P).items():
        if b in table:
            assert np.array_equal(M, table[b])
    validate(table, report=True)
    for b in (8, 12, 20, 40, 80):
        print(
            "degree",
            b,
            sum(e * (len(cyclo(q)) - 1) for q, e in orders(b).items()),
            [degree(b, j) for j in range(1, 6)],
        )
