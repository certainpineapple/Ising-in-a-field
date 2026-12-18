"""Independent verification of the Ising pressure by first returns to light layers.
Y=a/b, X=b^2*x. All polynomial coefficients are computed using Python integers.
The computation uses only responses at the strip ends.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
from time import perf_counter
import json


def poly_product(A, B, n):
    out = [0] * n
    for i, x in enumerate(A[:n]):
        if x:
            for j, y in enumerate(B[: n - i]):
                if y:
                    out[i + j] += x * y
    return out


def divide(A, B):
    if B[0] != 1:
        raise ArithmeticError("unit pivot required")
    v = list(A)
    for i in range(1, len(v)):
        v[i] -= sum(B[j] * v[i - j] for j in range(1, i + 1))
    return v


def unpack_log(rows):
    z, u, v, w = rows
    U, V = divide(u, z), divide(v, z)
    W = [a - b for a, b in zip(divide(w, z), poly_product(U, V, len(z)))]
    f = divide([j * a for j, a in enumerate(z)], z)
    return f, U, V, W


def solve_open(j, D, Y):
    """Two lengths, each with four coefficients of the endpoint markers."""
    if j < 1 or D < 1 or Y <= 0:
        raise ValueError("require j,D>=1, Y>0")
    a, b = Y.numerator, Y.denominator
    k = D // 2 + 1
    s = j + 2
    h = s // 2
    N = h * (k + 1) + ((s - 1) // 2) * k
    bits = (comb(N, min(D, N // 2)) * max(a, b) ** (2 * D)).bit_length() + 1
    clip = (1 << ((D + 1) * bits)) - 1
    mask = (1 << bits) - 1
    size = 1 << h
    vec = [[0] * size for _ in range(4)]
    vec[0][0] = 1
    mult = ((a * a, a * b), (a * b, b * b))

    def sweep(odd):
        for i in range(h - 1, -1, -1) if odd else range((s - 1) // 2):
            r = 2 * i + (1 if odd else 2)
            flag = 1 if r == 1 else (2 if r == s - 1 else 0)
            jump = 1 << i
            other = (jump >> 1) if odd else (jump << 1)
            if not flag:
                for base in range(0, size, 2 * jump):
                    for x in range(base, base + jump):
                        y = x + jump
                        c, d = mult[int(bool(x & other))]
                        for row in vec:
                            u, v = row[x], row[y]
                            row[x] = u + v
                            row[y] = ((c * u + d * v) << bits) & clip
            else:
                for b0 in (0, 2) if flag == 1 else (0, 1):
                    low, high = vec[b0], vec[b0 + flag]
                    for base in range(0, size, 2 * jump):
                        for x in range(base, base + jump):
                            y = x + jump
                            c, d = mult[int(bool(x & other))]
                            u, v = low[x], low[y]
                            high[x] += high[y]
                            high[y] = ((c * u + d * v) << bits) & clip
                            low[x] = u + v
                            low[y] = 0
        if not odd and s % 2 == 0:
            mid = size // 2
            for row in vec:
                for x in range(mid):
                    row[x] += row[mid + x]
                    row[mid + x] = 0

    res = []
    for col in range(1, k + 2):
        sweep(True)
        if col >= k:
            res.append(
                [
                    [(z >> (d * bits)) & mask for d in range(D + 1)]
                    for z in map(sum, vec)
                ]
            )
        if col <= k:
            sweep(False)
    return res


def step(j, D, Y):
    data = solve_open(j, D, Y)
    terms = [
        [v - u for u, v in zip(x, y)] for x, y in zip(*(unpack_log(t) for t in data))
    ]
    f, b, c, d = terms
    if b != c or b[1] != Y.numerator**2 or any(d[: j + 1]):
        raise ArithmeticError(("endpoint symmetry or locality", j))
    return f, b, d


def return_formula(data, D, Y):
    """data[j-1] = (x df_j/dx, b_j, c_j). Operations truncated mod x^(D+1)."""
    L = len(data)
    if D >= 2 * L or not (D >= 1 and L):
        raise ValueError("need D<2L")
    Q = lcm(*range(1, D + 1))
    tau = Y.numerator**2
    zero = [0] * (D + 1)
    unit = [1] + [0] * D
    F0 = [zero]
    b = [zero]
    c = [unit]
    for f, u, v in data:
        F0.append([0] + [(Q // d) * f[d] for d in range(1, D + 1)])
        b.append(u)
        vals = []
        for x in v[1:]:
            z, r = divmod(x, tau)
            if r:
                raise ArithmeticError("endpoint exponent")
            vals.append(z)
        c.append(vals + [0])  # highest slot not used when multiplied by b

    def prod(A, B):
        return poly_product(A, B, D + 1)

    def conv(A, B, j):
        out = zero[:]
        for i in range(j + 1):
            p = prod(A[i], B[j - i])
            for d, v in enumerate(p):
                out[d] += v
        return out

    # W = tau*x / C. P0_j = [(1-t)^2 F]_j with Q clearing denominators.
    W = [unit]
    for j in range(1, L + 1):
        vals = zero[:]
        for i in range(1, j + 1):
            for d, v in enumerate(prod(c[i], W[j - i])):
                vals[d] -= v
        W.append(vals)
        if any(vals[: min(2 * j - 1, D)]):
            raise ArithmeticError(("return on singleton", j))
    db = [zero] + [[v - u for v, u in zip(b[j], b[j - 1])] for j in range(1, L + 1)]
    y = [conv(db, W, j) for j in range(L + 1)]

    def untau(p):
        if p[0] or any(v % tau for v in p):
            raise ArithmeticError("nonexact endpoint weight")
        return [v // tau for v in p[1:]] + [0]

    if any(any(row[: min(2 * j - 1, D + 1)]) for j, row in enumerate(y) if j):
        raise ArithmeticError("return from vacuum")
    # Evaluation at t=1 after taking the length truncation.
    FF = [x - y for x, y in zip(F0[L], F0[L - 1])]
    cut = zero[:]
    for j in range(1, L + 1):
        p = conv(db, y, j)
        for d in range(D + 1):
            cut[d] += p[d]
    ysum = list(map(sum, zip(*y)))
    wsum = list(map(sum, zip(*W)))
    # Compute ysum^2/(tau*x) before truncating the degree D+1 term.
    add = divide(prod(ysum, untau(ysum)), wsum)
    # cut also needs its x^(D+1) coefficient for division by tau*x.
    cut_top = sum(
        sum(db[i][d] * y[j - i][D + 1 - d] for d in range(1, D + 1))
        for j in range(1, L + 1)
        for i in range(j + 1)
    )
    if cut_top % tau:
        raise ArithmeticError("nonintegral last slot")
    sub = untau(cut)
    sub[-1] = cut_top // tau
    out = []
    for d in range(D + 1):
        z, r = divmod(d * (FF[d] + Q * (add[d] - sub[d])), Q)
        if r:
            raise ArithmeticError("nonintegral pressure derivative")
        out.append(z)
    return out


def evaluate(D, Y, L=None, cache=None, verbose=False):
    if L is None:
        L = D // 2 + 1
    data = []
    start = perf_counter()
    if cache is not None:
        cache = Path(cache)
        cache.mkdir(parents=True, exist_ok=True)
    for j in range(1, L + 1):
        path = (
            cache / f"endpoint_{Y.numerator}_{Y.denominator}_{D}_{j}.json"
            if cache
            else None
        )
        if path and path.exists():
            row = json.loads(path.read_text("utf8"))
        else:
            row = step(j, D, Y)
            if path:
                path.write_text(
                    json.dumps(row, separators=(",", ":")) + "\n", encoding="utf8"
                )
        data.append(row)
        if verbose:
            print("length", j, "seconds", round(perf_counter() - start, 2), flush=True)
    return return_formula(data, D, Y)


def check(out, table, Y):
    rows = json.loads(Path(table).read_text("utf8"))["rows"]
    if len(rows) < len(out):
        raise ValueError("reference too short")
    a, b = Y.numerator, Y.denominator
    for j, x in enumerate(out):
        y = sum(c * a**i * b ** (2 * j - i) for i, c in enumerate(rows[j]))
        if x != y:
            raise ArithmeticError(("mismatch", j, x, y))
    return True


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("Y", type=F)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    vals = evaluate(args.degree, args.Y, cache=args.cache, verbose=True)
    if args.compare:
        check(vals, args.compare, args.Y)
        print("all marked coefficients match through", args.degree)
    if args.out:
        args.out.write_text(json.dumps(vals) + "\n", "utf8")
