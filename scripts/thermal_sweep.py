"""Temperature expansions with two-sided compression.
No stored data enter the sweep. Optional checks use axis17 and pressure46.
"""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from corner_sweep import Sweep


class Thermal(Sweep):
    def __init__(self, mode, t, prime=0):
        if mode not in ("wall", "bond"):
            raise ValueError("mode")
        super().__init__(1, t, prime)
        self.cold = mode == "wall"

    def update(self, A, w, full=False):
        # Four bits at each site. Contract input and left legs with the metric.
        n = self.n if full else self.t
        B = []
        for i, (h, c) in enumerate(zip(A, w, strict=True)):
            c = self.cast(c)
            l, r = h.shape[1], h.shape[-1]
            L = 1 if i == 0 else 2
            R = 1 if i + 1 == len(w) else 2
            z = self.zeros(n, L, l, 2, R, r)
            z[: self.t, 0, :, 0, 0, :] = (
                h[:, :, 0, :] if self.cold else self.red((1 - c) * h[:, :, 0, :])
            )
            if c:
                for left in range(L):
                    for down in range(2):
                        for up in range(2):
                            for right in range(R):
                                s = left + down + up + right
                                off = 4 - s if self.cold else s
                                metric = left + down if self.cold else 0
                                out = z[:, left, :, up, right, :]
                                for j in range(metric + 1):
                                    k = off + 2 * j
                                    u = min(n - k, self.t)
                                    if u > 0:
                                        mult = (-1) ** j * comb(metric, j) * c
                                        out[k : k + u] = self.red(
                                            out[k : k + u] + h[:u, :, down, :] * mult
                                        )
            B.append(z.reshape(n, L * l, 2, R * r))
        return B

    def pair(self, A, B):
        M = self.zeros(self.n, 1, 1)
        M[0, 0, 0] = self.one
        for a, b in zip(A, B, strict=True):
            c = self.mul(a[:, :, 0, :].transpose(0, 2, 1), M, self.n)
            d = self.mul(a[:, :, 1, :].transpose(0, 2, 1), M, self.n)
            z = self.mul(c, b[:, :, 0, :], self.n)
            w = self.mul(d, b[:, :, 1, :], self.n)
            if self.cold:
                w[2:] = self.red(w[2:] - w[:-2])
            M = self.red(z + w)
        return M[:, 0, 0]

    def rectangle(self, h, w, x):
        if min(h, w) < 0:
            raise ValueError
        if not h or not w:
            return [self.one] + [0] * (self.t - 1)
        z = self.solve([[x] * w] * h)
        assert all(v == 0 for v in z[1::2])
        return [int(v) if self.p else F(v) for v in z[::2]]

    def log_series(self, a):
        if a[0] != 1:
            raise ValueError
        b = [0]
        for j in range(1, len(a)):
            s = j * a[j] - sum(k * b[k] * a[j - k] for k in range(1, j))
            b.append(self.red(s * self.inv(j)))
        return b

    def pressure(self, x):
        # mixed difference, with square symmetry and fixed-plus exterior
        k = self.t - 1
        u = max(1, k - 1) if self.cold else k + 1

        def log(m, n):
            return self.log_series(self.rectangle(m, n, x))

        return [
            self.red(a - 2 * b + c)
            for a, b, c in zip(log(u, u), log(u, u - 1), log(u - 1, u - 1))
        ]


def brute(h, w, x, cold):
    # Independent spin enumeration. Return polynomial in q^2 or B.
    x = F(x)
    out = [F(0)] * (2 * h * w + 1)
    for a in range(1 << (h * w)):
        n = a.bit_count()
        e = 0
        for i in range(h * w):
            if a >> i & 1:
                if i % w + 1 < w:
                    e += a >> (i + 1) & 1
                e += a >> (i + w) & 1
        if cold:
            out[2 * n - e] += x**n
        else:
            wt = x**n * (1 - x) ** (h * w - n)
            for j in range(e + 1):
                out[j] += wt * comb(e, j)
    return out


def reference(mode, k, x):
    # Independent conversion of existing series, for checking only.
    x = F(x)
    f = "axis17.json" if mode == "wall" else "pressure46.json"
    rows = json.loads(
        (Path(__file__).resolve().parents[1] / "data" / f).read_text(encoding="utf-8")
    )["rows"]
    if mode == "wall":
        if k >= len(rows):
            raise ValueError("reference ends at 17")
        return [
            sum((F(c, i) * x**i for i, c in enumerate(row) if i), F(0))
            for row in rows[: k + 1]
        ]
    if 2 * k >= len(rows):
        raise ValueError("reference ends at 23")
    out = [F(0)]
    for j in range(1, k + 1):
        r = [0]
        for i in range(1, 2 * j + 1):
            r.append(F(sum(c * comb(2 * i - e, j) for e, c in enumerate(rows[i])), i))
        out.append(
            sum(
                x**a * sum(comb(a - 1, i - 1) * r[i] for i in range(1, a + 1))
                for a in range(1, 2 * j + 1)
            )
        )
    return out


def check(mode, k, x, p):
    obj = Thermal(mode, k + 1, p)
    got = obj.pressure(x)
    exp = [obj.cast(v) for v in reference(mode, k, x)]
    assert got == exp, (mode, k, got, exp)
    return max(map(len, obj.ranks), default=1), got[-1]


def small():
    for mode in ("wall", "bond"):
        for x in (F(0), F(2, 7), F(1)):
            for h, w in ((1, 1), (2, 3), (3, 3)):
                z = brute(h, w, x, mode == "wall")
                for t in (3, 5, 8):
                    a = Thermal(mode, t).rectangle(h, w, x)
                    assert a == (z + [0] * t)[:t], (mode, h, w, t, x, a, z)


if __name__ == "__main__":
    from argparse import ArgumentParser
    from time import perf_counter

    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--order", type=int, default=7)
    pa.add_argument("--x", type=F, default=F(2, 7))
    pa.add_argument("--prime", type=int, default=1000003, help="0 uses rationals")
    pa.add_argument("--mode", choices=("wall", "bond", "both"), default="both")
    pa.add_argument("--small", action="store_true")
    opt = pa.parse_args()
    if opt.order < 1:
        pa.error("order must be positive")
    if opt.prime and (
        opt.prime <= opt.order
        or any(opt.prime % d == 0 for d in range(2, int(opt.prime**0.5) + 1))
    ):
        pa.error("use a prime larger than the order, or zero")
    if opt.small:
        small()
        print("54 rational small rectangle comparisons passed", flush=True)
    for mode in ("wall", "bond"):
        if opt.mode not in (mode, "both"):
            continue
        start = perf_counter()
        peak, last = check(mode, opt.order, opt.x, opt.prime)
        print(
            mode,
            "order",
            opt.order,
            "max rank",
            peak,
            "last",
            last,
            "seconds",
            round(perf_counter() - start, 3),
            flush=True,
        )
