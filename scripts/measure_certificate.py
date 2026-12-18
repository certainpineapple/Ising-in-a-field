"""Verify a dual inequality everywhere on [0,1], without an LP solver.

Inputs are exact intervals and decimal rationals. The zeros enter only
through a positive probability measure. No sampled inequality is trusted.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import json

from strip_bounds import decimal_end

HERE = Path(__file__).resolve().parents[1] / "data" / "field_constraints"
U = 1 << 176


@lru_cache(None)
def parameters(h):
    """Rational enclosure of y=sinh(h)^2, r=sinh(h)*cosh(h)."""
    d = Decimal(h)
    if not d.is_finite() or d <= 0:
        raise ValueError("positive field required")
    with localcontext() as ctx:
        ctx.prec = max(85, len(d.as_tuple().digits) + 6)
        t = (2 * d).exp()
        l, u = F(t.next_minus()), F(t.next_plus())
    assert l > 1
    return (l + 1 / l - 2) / 4, (u + 1 / u - 2) / 4, (l - 1 / l) / 4, (u - 1 / u) / 4


def build(table, cert):
    tag, sign, at, eps = (cert[k] for k in ("objective", "sign", "target", "epsilon"))
    if tag not in ("m", "p") or sign not in (-1, 1) or not 0 < F(eps) < F(at):
        raise ValueError("invalid target")
    cells = {r["H"]: r for r in table["values"]}
    # Q = sign*target - sum d_i*known_kernel_i
    combo = {(tag, at): F(sign)}
    constant = F(0)
    offset = F(sign if tag == "p" else 0)
    for kind, h, weight in cert["terms"]:
        a = F(weight)
        if kind in ("p", "m"):
            l, u = map(F, cells[h][kind])
            assert l <= u
            constant += min(a * l, a * u)
            if kind == "p":
                offset -= a
        elif not ((kind == "chi" and a >= 0) or (kind == "ghs" and a <= 0)):
            raise ValueError("invalid coefficient or direction for inequality")
        combo[kind, h] = combo.get((kind, h), F(0)) - a
    l, u = map(F, table["p0"])
    constant += min(offset * l, offset * (u + F(eps)))
    # Each group encodes l*log(x+y) + a/(x+y)+b/(x+y)^2+c/(x+y)^3.
    # x and y are on the dyadic grid with unit 1/U, as are a,b,c.
    groups = {}

    def accumulate(yl, yh, k, lo, hi):
        if not lo:
            return
        assert lo <= hi and yl > 0
        if not k:  # log increasing
            assert lo == hi
            y = (yl * U) // 1 if lo > 0 else -((-yh * U) // 1)
        else:  # negative powers decreasing
            y = -((-yh * U) // 1) if lo > 0 else (yl * U) // 1
        assert y > 0
        row = groups.setdefault(y, [F(0), 0, 0, 0])
        row[k] += lo if not k else (lo * U) // 1

    for (kind, h), a in combo.items():
        yl, yh, rl, rh = parameters(h)

        def add(k, p, q):
            accumulate(yl, yh, k, min(a * p, a * q), max(a * p, a * q))

        if kind == "p":
            add(0, F(1, 2), F(1, 2))
        if kind == "m":
            add(1, rl, rh)
        if kind == "chi":
            z = F(h)
            add(1, z * (1 + 2 * yl), z * (1 + 2 * yh))
            add(2, -2 * z * rh**2, -2 * z * rl**2)
        if kind == "ghs":
            z = F(h) ** 2
            add(1, 4 * z * rl, 4 * z * rh)
            add(2, -6 * z * rh * (1 + 2 * yh), -6 * z * rl * (1 + 2 * yl))
            add(3, 8 * z * rl**3, 8 * z * rh**3)
    yl, yh, _, _ = parameters(eps)
    accumulate(yl, yh, 0, -offset / 2, -offset / 2)
    return constant, groups


def log_lower(c, k):
    """floor of a lower bound on U*c*ln(k/U). Decimal.ln is correctly rounded."""
    if not c:
        return 0
    with localcontext() as ctx:
        ctx.prec = 75
        y = Decimal(k) / Decimal(U)
        if c > 0:
            v = y.next_minus().ln().next_minus()
        else:
            v = y.next_plus().ln().next_plus()
    return (U * c * F(v)) // 1


def power_lower(groups, x, width, n):
    """A lower polynomial on 0<=t<=1 for U*Q((x+width*t)/U)."""
    p = [0] * (n + 1)
    for y, (log, a, b, c) in groups.items():
        r = x + y
        assert 4 * width <= r
        a, b, c = a * U * r * r, b * U * U * r, c * U**3
        den = r**3
        p[0] += (a + b + c) // den + log_lower(log, r)
        k, d = log.numerator * U, log.denominator
        u, v = 1, 1
        for j in range(1, n + 1):
            u, v = -u * width, v * r
            s = a + (j + 1) * b + comb(j + 2, 2) * c
            p[j] += (u * (s * j * d - k * den)) // (v * den * j * d)
        # Alternating binomial and log remainders bounded separately.
        j = n + 1
        s = abs(a) + (j + 1) * abs(b) + comb(j + 2, 2) * abs(c)
        p[0] += (-abs(u) * width * (s * j * d + abs(k) * den)) // (v * r * den * j * d)
    return p


@lru_cache(None)
def basis(n):
    return [
        [comb(i, j) * (factorial(n) // comb(n, j)) for j in range(i + 1)]
        for i in range(n + 1)
    ]


def bernstein(p):
    return [sum(c * v for c, v in zip(row, p)) for row in basis(len(p) - 1)]


def split(row):
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [(a + b) // 2 for a, b in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def global_lower(groups, degree=19, depth=14, precision=11, stats=None):
    """Every entry is rounded down, including the de Casteljau subdivisions."""
    if degree < 1 or depth < 0 or precision < 1:
        raise ValueError("invalid enclosure settings")
    x = 0
    scale0 = factorial(degree) * U
    y = min(groups)
    assert y >= 8
    blocks = []
    while x < U:
        h = min(U - x, (x + y) // 8)
        blocks.append(bernstein(power_lower(groups, x, h, degree)))
        x += h
    threshold = min(min(b[0], b[-1]) for b in blocks)
    tolerance = scale0 // (10**precision)
    leaves = 0

    def certify(b, d):
        nonlocal threshold, leaves
        low = min(b)
        if low >= threshold - tolerance or d == 0:
            leaves += 1
            return low
        l, r = split(b)
        threshold = min(threshold, l[-1])
        return min(certify(l, d - 1), certify(r, d - 1))

    result = min(certify(b, depth) for b in blocks)
    if stats is not None:
        stats.update(blocks=len(blocks), leaves=leaves)
    return F(result, scale0)


def verify(table, cert, **options):
    constant, groups = build(table, cert)
    return cert["sign"] * (constant + global_lower(groups, **options))


def check_all(folder=HERE):
    data = json.loads((folder / "anchor_table.json").read_text(encoding="utf-8"))
    certs = json.loads(
        (folder / "measure_multipliers.json").read_text(encoding="utf-8")
    )
    ans = {}
    for cert in certs:
        v = verify(data, cert)
        key = cert["objective"], cert["sign"]
        ans[key] = v
    return ans


if __name__ == "__main__":
    answer = check_all()
    for t in ("m", "p"):
        print(
            t,
            decimal_end(answer[t, 1], False, 15),
            decimal_end(answer[t, -1], True, 15),
        )
