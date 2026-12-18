"""Certified boundary selection and long-square estimates.

Use exact rational q=exp(-2K), X=exp(-2|H|). Only short columns are enumerated.
The integer representing a row has bit 0 at the first column, 1 means a minus spin.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from intervals import ln_bounds, decimal


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    u = [row[:] + z for row, z in zip(a, eye(n))]
    for i in range(n):
        pivot = u[i][i]
        if pivot <= 0:
            raise ValueError("expected a positive definite principal minor")
        u[i] = [v / pivot for v in u[i]]
        for j in range(n):
            if j != i:
                c = u[j][i]
                u[j] = [v - c * w for v, w in zip(u[j], u[i])]
    return [row[n:] for row in u]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in a]


def trace(a):
    return sum((row[i] for i, row in enumerate(a)), F(0))


def trace_mul(a, b):
    return sum((x * y for r, c in zip(a, zip(*b)) for x, y in zip(r, c)), F(0))


class Strips:
    """Column contraction with either two fixed outer rows or periodic sides."""

    nu = 1

    def __init__(self, n, q, X):
        if not (
            isinstance(n, int)
            and n >= 3
            and isinstance(q, F)
            and isinstance(X, F)
            and 0 < q < 1
            and 0 < X < 1
        ):
            raise ValueError("integer n>=3 and fractions 0<q,X<1 required")
        self.n, self.q, self.X = n, q, X
        self.calls = 0
        self.max_width = 0
        self._sum = lru_cache(None)(self._contract)
        self._basis = lru_cache(None)(self._build)

    def _build(self, w, cyclic):
        a, b = self.q.numerator, self.q.denominator
        u, v = self.X.numerator, self.X.denominator
        size = 1 << w
        bond_count = w if cyclic else w + 1
        denom = (v**w * b ** (w + bond_count)) ** self.n
        pairs = [
            [(j, j + (1 << i)) for j in range(size) if not j & (1 << i)]
            for i in range(w)
        ]
        horizontal = [
            a ** x.bit_count() * b ** (w - x.bit_count()) for x in range(size)
        ]
        coeff = {}
        for code in [0] if cyclic else range(4):
            table = []
            for x in range(size):
                h = x.bit_count()
                z = (x ^ (x >> 1)) & ((1 << (w - 1)) - 1)
                r = z.bit_count()
                first, last = x & 1, x >> (w - 1)
                if cyclic:
                    r += first ^ last
                else:
                    r += (first ^ (code & 1)) + (last ^ (code >> 1))
                table.append(a**r * b ** (bond_count - r) * u**h * v ** (w - h))
            coeff[code, None] = table
            pos = 0 if cyclic else w // 2
            for sign in (0, 1):
                coeff[code, sign] = [
                    z if (x >> pos) & 1 == sign else 0 for x, z in enumerate(table)
                ]
        return denom, pairs, horizontal, coeff

    def _contract(self, w, left, right, count, prefix):
        self.calls += 1
        self.max_width = max(self.max_width, w)
        cyclic = left is None
        if not (0 <= count <= self.n and 0 <= prefix < (1 << count)):
            raise ValueError("bad row prefix")
        if w == 0 and not cyclic and not count:
            return self.q ** (left ^ right).bit_count()
        if w <= 0 or (count and not cyclic and w % 2 == 0):
            raise ValueError("need a valid middle row")
        a, b = self.q.numerator, self.q.denominator
        den, pairs, horizontal, coeff = self._basis(w, cyclic)
        layers = []
        for i in range(self.n):
            code = 0 if cyclic else ((left >> i) & 1) + 2 * ((right >> i) & 1)
            layers.append(coeff[code, (prefix >> i) & 1 if i < count else None])
        total = 0
        for root, weight in enumerate(layers[0]):
            if not weight:
                continue
            vec = [0] * (1 << w)
            vec[root] = weight
            for layer in layers[1:]:
                for plane in pairs:
                    for i, j in plane:
                        x, y = vec[i], vec[j]
                        vec[i], vec[j] = b * x + a * y, a * x + b * y
                vec = [c * z for c, z in zip(layer, vec)]
            total += sum(c * horizontal[root ^ i] for i, c in enumerate(vec))
        return F(total, den)

    def periodic(self, length, count=0, prefix=0):
        return self._sum(length, None, None, count, prefix)

    def _ends(self, x, y, count):
        if count:
            return min(x, y), max(x, y)
        # Simultaneous translation of both entire rows leaves the kernel invariant.
        mask = (1 << self.n) - 1
        best = (min(x, y), max(x, y))
        for _ in range(1, self.n):
            x = ((x << 1) & mask) | (x >> (self.n - 1))
            y = ((y << 1) & mask) | (y >> (self.n - 1))
            best = min(best, (min(x, y), max(x, y)))
        return best

    def fixed(self, length, x, y, count=0, prefix=0):
        a, b = self._ends(x, y, count)
        return self._sum(length - 1, a, b, count, prefix)


class Selection:
    def __init__(self, strips, s, t):
        if not (isinstance(s, int) and isinstance(t, int) and 1 <= t < s):
            raise ValueError("require 1<=t<s")
        self.box, self.s, self.t = strips, s, t
        self.zs, self.zt = strips.periodic(s), strips.periodic(t)
        self.rows = []
        self.inv = []
        self.residual = F(1)
        self.history = []

    def kernel(self, length, count=0, prefix=0):
        return [
            [self.box.fixed(length, x, y, count, prefix) for y in self.rows]
            for x in self.rows
        ]

    def deficit(self, count=0, prefix=0):
        used = trace_mul(self.inv, self.kernel(2 * self.s, count, prefix))
        return (self.box.periodic(self.s, count, prefix) - used) / self.zs

    def step(self):
        if not self.residual:
            raise StopIteration("zero residual")
        row = 0
        for i in range(self.box.n):
            mass = self.box.periodic(self.t, i + 1, row) / self.zt
            if self.deficit(i + 1, row) < self.residual * mass:
                row |= 1 << i
        e = self.residual
        self.rows.append(row)
        self.inv = inverse(self.kernel(self.s))
        self.residual = self.deficit()
        if not (0 <= self.residual < e):
            raise ArithmeticError("residual did not decrease")
        self.history.append((row, e, self.residual))
        return row

    def specified(self, rows):
        """Use a supplied independent list. Only the measured error is certified."""
        if self.rows or not rows or any(x < 0 or x >= (1 << self.box.n) for x in rows):
            raise ValueError("start from an empty selection and use valid rows")
        self.rows = list(rows)
        try:
            self.inv = inverse(self.kernel(self.s))
            self.residual = self.deficit()
        except ValueError:
            self.rows, self.inv, self.residual = [], [], F(1)
            raise
        if not 0 <= self.residual < 1:
            raise ArithmeticError("invalid residual")

    def select(self, eps, cap=None):
        if eps < 0 or eps >= 1:
            raise ValueError("require 0<=eps<1")
        while self.residual > eps and (cap is None or len(self.rows) < cap):
            self.step()
        return self.residual <= eps

    def moments(self, powers):
        if not self.rows or min(powers) < 1:
            raise ValueError("select a row and request positive powers")
        h = self.kernel(2 * self.s)
        plus = self.kernel(2 * self.s, 1, 0)
        ho = [[2 * x - y for x, y in zip(r, c)] for r, c in zip(plus, h)]
        left = [[z / self.zs for z in r] for r in self.inv]
        u, w = mul(left, h), mul(left, ho)
        z = eye(len(u))
        out = {}
        for j in range(1, max(powers) + 1):
            if j in powers:
                out[j] = trace_mul(z, u), trace_mul(z, w)
            z = mul(z, u)
        return out


def physical(sel, bits=90, negative=False):
    n, s, X, q = sel.box.n, sel.s, sel.box.X, sel.box.q
    if n % s or n < 3:
        raise ValueError("need n=ds>=3")
    d, N = n // s, sel.box.nu * n * n
    data = sel.moments([d, 2 * d])
    a, w = data[d]
    c = data[2 * d][0]
    err = d * sel.residual
    upper = min(F(1), a + err)
    if a <= 0 or c <= 0 or c > upper**2:
        raise ArithmeticError("invalid compressed moments")
    # Physical t_n includes the all-plus weight, which is common to both powers.
    lo0, hi0 = ln_bounds(1 / (q * q * X), bits)
    lo1, hi1 = ln_bounds(sel.zs, bits)
    l = lo0 / 2 + (d * lo1 + ln_bounds(a, bits)[0]) / N
    h = hi0 / 2 + (d * hi1 + ln_bounds(upper, bits)[1]) / N
    mlo = max(F(0), (w - err) / upper)
    mhi = min(F(1), (w + err) / a)
    # Both estimates use the same pivots. x_n is bounded without subtraction of logs.
    x = 1 - c * c / upper**4
    z = X ** (sel.box.nu * n)
    plo = l - 2 * z / (sel.box.nu * n * (1 - X))
    mtop = min(F(1), mhi + 4 * z / (1 - X))
    if x <= F(1, 8):
        beta = (1 - 4 * x) / (1 - 2 * x)
        plo = max(plo, l + ln_bounds(beta, bits)[0] / (4 * N))
        mtop = min(mtop, mhi / beta)
    if not (0 <= x <= 1 and plo <= h and 0 <= mlo <= mtop <= 1):
        raise ArithmeticError("inconsistent intervals")
    return {
        "p": (plo, h),
        "M": (-mtop, -mlo) if negative else (mlo, mtop),
        "x_bound": x,
        "square": (l, h),
        "square_m": (mlo, mhi),
        "q_d": a,
        "q_2d": c,
        "w_d": w,
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("s", type=int)
    parser.add_argument("t", type=int)
    parser.add_argument("q", type=F)
    parser.add_argument("X", type=F)
    parser.add_argument("--cap", type=int, default=10)
    parser.add_argument("--eps", type=F, default=F(1, 10**10))
    parser.add_argument("--places", type=int, default=14)
    parser.add_argument("--negative", action="store_true")
    parser.add_argument("--tilted", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.t < args.s or args.n % args.s or args.places < 1 or args.cap < 1:
        parser.error("require 1<=t<s, n divisible by s, positive places and cap")
    from tilted_profiles import TiltedStrips

    box = (TiltedStrips if args.tilted else Strips)(args.n, args.q, args.X)
    sel = Selection(box, args.s, args.t)
    done = sel.select(args.eps, args.cap)
    out = physical(sel, 4 * args.places + 18, args.negative)
    print("rows", sel.rows)
    print(
        "target attained",
        done,
        "strip queries",
        box.calls,
        "max free spins",
        box.max_width,
    )
    print("residual <=", decimal(sel.residual, args.places, True))
    print("x <=", decimal(out["x_bound"], args.places, True))
    for key in ("p", "M"):
        l, h = out[key]
        print(
            key,
            "in",
            "["
            + decimal(l, args.places, False)
            + ", "
            + decimal(h, args.places, True)
            + "]",
        )
