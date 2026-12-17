"""Generate the inverse equation of state from the tensor sweep alone.
No stored coefficients are accessed by generate().  --check reads an old
table only after reconstruction. NumPy is needed by corner_sweep.
"""

from fractions import Fraction as F
from rebuild_polynomials import degree, cap as bound
import json
from pathlib import Path
from corner_sweep import Sweep, step_box
from corner_words import primes


def product(a, b, n, p):
    c = [0] * (n + 1)
    for i, x in enumerate(a[: n + 1]):
        for j, y in enumerate(b[: n + 1 - i]):
            c[i + j] += x * y
    return [v % p for v in c]


def power(a, h, n, p):
    b = [1]
    while h:
        if h & 1:
            b = product(a, b, n, p)
        h //= 2
        if h:
            a = product(a, a, n, p)
    return b


def sample(n, v, p):
    t = (n + 2) // 2
    y = pow(v + 1, -1, p)
    w = Sweep(y, t, p)
    j = w.ratio(*step_box(t))
    out = [0]
    norm = (y * (1 - y)) % p
    for i in range(1, n + 1):
        m = 2 * i - 1
        a = power(j, m, i, p)
        out.append((a[i - 1] - a[i]) * pow(m * pow(norm, i, p), -1, p) % p)
    return out, max(map(len, w.ranks), default=1)


def interpolate(a, p):
    # Nodes 1..len(a); Newton differences in ascending monomial basis.
    c = [0] * len(a)
    w = [1]
    for j in range(len(c)):
        for i, y in enumerate(w):
            c[i] = (c[i] + a[0] * y) % p
        a = [(y - x) % p for x, y in zip(a, a[1:])]
        if a:
            r = pow(j + 1, -1, p)
            w = [(y * r - x) % p for x, y in zip(w + [0], [0] + w)]
    return c


def generate(n, report=False):
    if n < 1:
        raise ValueError("positive order")
    cap = max(map(degree, range(1, n + 1)))
    z = [[0]] + [[0] * (degree(j) + 1) for j in range(1, n + 1)]
    M = 1
    for p in primes(max(2 * n + 1, cap + 3)):
        a = []
        rank = 0
        for v in range(1, cap + 2):
            values, m = sample(n, v, p)
            a.append(values)
            rank = max(rank, m)
        inv = pow(M, -1, p)
        for j, row in enumerate(z[1:], 1):
            c = interpolate([x[j] for x in a], p)
            if any(c[len(row) :]):
                raise ArithmeticError("interpolation degree")
            for i, y in enumerate(row):
                x = y + M * (((c[i] - y) * inv) % p)
                row[i] = x - p * M if 2 * x > p * M else x
        M *= p
        if report:
            print(
                "prime",
                p,
                "samples",
                len(a),
                "rank",
                rank,
                "bits",
                M.bit_length(),
                flush=True,
            )
        if M > 2 * bound(n):
            break
    else:
        raise ArithmeticError("need more safe primes")
    for j, row in enumerate(z[1:], 1):
        if any(abs(v) > bound(j) for v in row):
            raise ArithmeticError("coefficient bound")
        while row and row[-1] == 0:
            row.pop()
    return z


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, default=7)
    p.add_argument("--save", type=Path)
    p.add_argument("--check", action="store_true")
    p.add_argument("--q", type=F)
    p.add_argument("--y", type=F, default=F(1, 2))
    args = p.parse_args()
    if not __debug__:
        p.error("run without -O")
    z = generate(args.n, True)
    print("last", z[-1])
    if args.check:
        from pressure_inverse import load_table

        base = load_table()
        k = min(len(base), len(z))
        if z[:k] != base[:k]:
            raise ArithmeticError("table disagrees")
        print("repository table matched through", k - 1)
    if args.save:
        args.save.write_text(
            json.dumps(
                dict(variable="v=(1-Y)/Y", quantity="D_n=(Y*(1-Y))^n * B[n](v)", B=z),
                indent=1,
            )
            + "\n",
            encoding="utf8",
        )
    if args.q:
        from inverse_bounds import bounds
        from intervals import decimal

        result = bounds(args.q, args.y, args.n, table=z)
        for k in ("p", "M", "chi"):
            if k in result:
                l, h = result[k]
                print(k, decimal(l, 17, False), decimal(h, 17, True))
