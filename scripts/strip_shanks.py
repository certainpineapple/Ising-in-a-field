"""All-temperature Ising high-field polynomials via four all-plus diagonal strips.
No cylindrical eigensolver. Open sides at t=0 and t=2k.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
from time import perf_counter
import json


def decode(n, base, d):
    """Balanced digits. Caller supplies a proven sufficient base."""
    result = []
    for _ in range(d + 1):
        n, v = divmod(n + base // 2, base)
        result.append(v - base // 2)
    if n:
        raise ArithmeticError("unconsumed high digits")
    return result


def horner(row, base):
    z = 0
    for t in reversed(row):
        z = z * base + t
    return z


def logmarked(V):
    # Valid in any characteristic-zero coefficient ring, with V[0]=1.
    if V[0] != 1:
        raise ValueError("unit constant required")
    W = [0]
    for i in range(1, len(V)):
        W.append(i * V[i] - sum(W[j] * V[i - j] for j in range(1, i)))
    return W


def polybase(D):
    # |j p_j(Y)| <= 1 on [0,1] by Lee-Yang.
    return 1 << (6 * D + 4)


def count(s, k):
    return (s // 2) * k + ((s - 1) // 2) * (k - 1)


def open_strip(s, D, verbose=False):
    """Return two bivariate partition polynomials with lengths k and k+1."""
    if s < 2 or D < 1:
        raise ValueError("require s>=2, D>=1")
    h = s // 2
    k = D // 2 + 1
    N = count(s, k + 1)
    bits = comb(N, min(D, N // 2)).bit_length() + 1
    stride = (2 * D + 1) * bits
    trim = (1 << ((D + 1) * stride)) - 1
    size = 1 << h
    v = [0] * size
    v[0] = 1
    t0 = perf_counter()

    def sweep(odd):
        for i in range(h - 1, -1, -1) if odd else range((s - 1) // 2):
            jump = 1 << i
            other = (jump >> 1) if odd else (jump << 1)
            for a in range(0, size, 2 * jump):
                for x in range(a, a + jump):
                    y = x + jump
                    p, q = v[x], v[y]
                    v[x] = p + q
                    v[y] = (
                        ((p << bits) + q) << (stride if x & other else stride + bits)
                    ) & trim
        if not odd and s % 2 == 0:
            for x in range(size // 2):
                v[x] += v[x + size // 2]
                v[x + size // 2] = 0

    def unpack(z, N):
        mask = (1 << bits) - 1
        rows = []
        for j in range(D + 1):
            row = [(z >> (stride * j + bits * i)) & mask for i in range(2 * j + 1)]
            if sum(row) != comb(N, j):
                raise ArithmeticError(("Y=1", s, D, j, N))
            rows.append(row)
        return rows

    out = []
    for i in range(1, k + 2):
        sweep(True)
        if i >= k:
            out.append(unpack(sum(v), count(s, i)))
        if verbose and (i % (max(1, k // 4)) == 0 or i == k + 1):
            print(
                "steps",
                s,
                "columns",
                i,
                "time",
                round(perf_counter() - t0, 2),
                flush=True,
            )
        if i <= k:
            sweep(False)
    return out


def strip(s, D, verbose=False):
    B = polybase(D) * (2 * s + 1)
    p, q = open_strip(s, D, verbose)
    f, g = [logmarked([horner(row, B) for row in z]) for z in (p, q)]
    rows = [decode(y - x, B, 2 * j) for j, (x, y) in enumerate(zip(f, g))]
    if any(sum(r) != (s - 1) * (-1) ** (d + 1) for d, r in enumerate(rows) if d):
        raise ArithmeticError("log at Y=1")
    return rows


def combine(s, rows, D=None, strict=True, extra=None):
    """Return j*[X^j]P. D defaults to 2*s+3 inclusive."""
    if s < 2 or len(rows) != 4:
        raise ValueError("four strips, first length s>=2")
    if D is None:
        D = 2 * s + 3
    if D > 2 * s + 3 and strict:
        raise ValueError("outside certified range")
    if D < s + 3 or any(len(a) <= D for a in rows):
        raise ValueError("not enough orders")
    B = polybase(D)
    Q = lcm(*range(1, D + 1))
    f = [[0] + [(Q // j) * horner(a[j], B) for j in range(1, D + 1)] for a in rows]
    a, b, c = ([y - x for x, y in zip(f[i], f[i + 1])] for i in range(3))
    u = [y - x for x, y in zip(a, b)]
    v = [y - x for x, y in zip(b, c)]
    den = [x - y for x, y in zip(u, v)]
    p = s + 1
    if any(u[:p]) or any(v[: p + 1]) or den[p] != Q * B**2 * (2 * B * (1 - B)) ** s:
        raise ArithmeticError("leading coefficient")
    corr = [0] * (D + 1)
    result = [[0]]
    for d in range(1, D + 1):
        if d >= p + 2:
            r = sum(v[i] * v[d + p - i] for i in range(p + 1, d))
            r -= sum(den[i] * corr[d + p - i] for i in range(p + 1, d - 1))
            corr[d], rem = divmod(r, den[p])
            if rem:
                raise ArithmeticError(("nonintegral correction", d))
        val, rem = divmod((c[d] + corr[d]) * d, Q)
        if rem:
            raise ArithmeticError(("nonintegral result", d))
        if extra and d in extra:
            val += extra[d]
        poly = decode(val, B, 2 * d)
        if sum(poly) != (-1) ** (d + 1) or poly[0] != 0:
            raise ArithmeticError(("unweighted", d))
        result.append(poly)
    return result


def build(s, D, directory=None, verbose=False):
    out = []
    for j in range(s, s + 4):
        fn = Path(directory) / f"plus_{j}_{D}.json" if directory else None
        if fn and fn.exists():
            z = json.loads(fn.read_text("utf8"))
            if z["s"] != j or z["D"] != D:
                raise ValueError("cached strip metadata")
            rows = z["rows"]
        else:
            rows = strip(j, D, verbose)
            if fn:
                fn.write_text(
                    json.dumps({"s": j, "D": D, "rows": rows}, separators=(",", ":"))
                    + "\n",
                    "utf8",
                )
        out.append(rows)
    return out


def save(file, s, rows, kind="all-plus four-strip formula"):
    data = {
        "quantity": "j [X^j] (p - 2K - abs(H))",
        "X": "exp(-2 abs(H))",
        "Y": "exp(-4 K)",
        "index": "rows[j][e] multiplies Y^e",
        "method": kind,
        "first_span": s,
        "width": (s + 3) // 2,
        "first_excluded": len(rows),
        "rows": rows,
    }
    Path(file).write_bytes(
        (json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode("utf8")
    )


def compare(rows, file):
    ref = json.loads(Path(file).read_text("utf8"))["rows"]
    if len(ref) < len(rows):
        raise ValueError("comparison file too short")
    bad = [i for i, (x, y) in enumerate(zip(rows, ref)) if x != y]
    if bad:
        raise ArithmeticError(("disagreement", bad))
    print("matched through", min(len(rows), len(ref)) - 1, flush=True)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("s", type=int)
    ap.add_argument("out", type=Path)
    ap.add_argument("--cache", type=Path)
    ap.add_argument(
        "--through", type=int, help="last certified order, defaults to 2s+3"
    )
    ap.add_argument("--compare", type=Path)
    a = ap.parse_args()
    if a.cache:
        a.cache.mkdir(exist_ok=True, parents=True)
    D = 2 * a.s + 3 if a.through is None else a.through
    if not a.s >= 2 or not a.s + 3 <= D <= 2 * a.s + 3:
        ap.error("require s>=2 and s+3<=D<=2s+3")
    strips = build(a.s, D, a.cache, True)
    result = combine(a.s, strips, D)
    a.out.parent.mkdir(exist_ok=True, parents=True)
    if a.compare:
        compare(result, a.compare)
    save(a.out, a.s, result)
    print("max width", (a.s + 3) // 2, "degree", D, flush=True)
