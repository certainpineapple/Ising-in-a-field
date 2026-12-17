"""Critical pressure, magnetization and susceptibility. Numerical evaluation. No fitted amplitudes. Uses mpmath, without finite-N error claims."""

from math import comb
from mpmath import mp
from pressure_inverse import load_table, evalpoly
from matching_moments import power

# 1-2*alpha: 1/15,17/15,23/15,31/15,33/15,39/15.
from critical_signs import default_modes


def critical_moments(n, table=None):
    B = load_table() if table is None else table
    if not 1 <= n < len(B):
        raise ValueError("insufficient coefficient data")
    y = 3 - 2 * mp.sqrt(2)
    a = [mp.one] + [evalpoly(row, 1 / y - 1) for row in B[1 : n + 1]]
    c = y * (1 - y) / 4
    return [mp.one] + [c**i * power(a, 2 * i, i)[i] for i in range(1, n + 1)]


def binomial_row(s, n):
    r = [mp.one]
    for j in range(1, n + 1):
        r.append(r[-1] * (s + j - 1) / j)
    return r


def diff(a, n, j):
    return mp.fsum((-1) ** l * comb(j, l) * a[n + l] for l in range(j + 1))


def integrated(s, x, t):
    # sum_{j>=1} (s)_j/(j! j) x^j; also return difference from x=1.
    full = mp.digamma(1) - mp.digamma(1 - s)
    if x < mp.mpf(".5"):
        val = s * x * mp.hyper([1, 1, 1 + s], [2, 2], x)
        return val, full - val
    v = t * t
    delta = mp.log1p(-v) + v ** (1 - s) * mp.hyp2f1(1, 1 - s, 2 - s, v) / (1 - s)
    return full - delta, delta


class CriticalSeries:
    def __init__(self, n=46, modes=2, table=None, powers=None):
        self.n = n
        if powers is None:
            if not 2 <= modes <= len(default_modes):
                raise ValueError("choose between two and six modes")
            powers = default_modes[:modes]
        k = len(powers)
        self.s = s = [mp.mpf(p) / 15 for p in powers]
        self.r = r = n + 2 - k
        if (
            r < 1
            or k < 2
            or powers[0] != 7
            or len(set(powers)) != k
            or min(s) <= -r
            or max(s[1:]) >= s[0]
            or any(j % 15 == 0 for j in powers)
        ):
            raise ValueError("invalid exponents")
        self.K2 = mp.asinh(1)
        self.p0 = mp.log(2) / 2 + 2 * mp.catalan / mp.pi
        self.a = a = critical_moments(n, table)
        c = [binomial_row(z, n) for z in s]
        self.c = c
        ref = c[0][r]
        rows = [[mp.rf(1 - z, j) for z in s] for j in range(k - 1)]
        rhs = [mp.rf(r + 1, j) * diff(a, r, j) / ref for j in range(k - 1)]
        rows.append(
            [
                (
                    mp.digamma(1)
                    - mp.digamma(1 - z)
                    - mp.fsum(v[j] / j for j in range(1, r))
                )
                / v[r]
                for z, v in zip(s, c)
            ]
        )
        rhs.append(
            (
                2 * (self.K2 + mp.log(2) - self.p0)
                - mp.fsum(a[j] / j for j in range(1, r))
            )
            / ref
        )
        self.C = list(mp.lu_solve(rows, rhs))
        self.L = [u * ref / v[r] for u, v in zip(self.C, c)]
        self.amplitude = self.L[0]
        self.poly = [
            a[j] - mp.fsum(u * v[j] for u, v in zip(self.L, c)) for j in range(r)
        ]
        self.rpoly = [
            (2 * j + 1) * p - 2 * (j + 1) * (self.poly[j + 1] if j + 1 < r else 0)
            for j, p in enumerate(self.poly)
        ]

    def coefficient(self, j):
        if j < self.r:
            return self.a[j]
        return mp.fsum(
            u * mp.rf(z, j) / mp.factorial(j) for u, z in zip(self.L, self.s)
        )

    def solve(self, h):
        h = mp.mpf(h)
        if h == 0:
            return {"M": mp.zero, "chi": mp.inf, "p": self.p0, "dp": mp.zero}
        t = mp.tanh(abs(h))
        x = 1 / mp.cosh(h) ** 2
        m = t * evalpoly(self.poly, x)
        R = evalpoly(self.rpoly, x)
        parts, ds = [], []
        for z, u in zip(self.s, self.L):
            m += u * t ** (1 - 2 * z)
            R += u * (1 - 2 * z) * t ** (-2 * z)
            f, d = integrated(z, x, t)
            parts.append(u * f)
            ds.append(u * d)
        val = mp.fsum(parts) + mp.fsum(
            c * x**j / j for j, c in enumerate(self.poly) if j
        )
        logx = mp.log1p(-t * t) if x >= mp.mpf(".5") else mp.log(x)
        dp = (
            -logx
            + mp.fsum(ds)
            - mp.fsum(c * mp.expm1(j * logx) / j for j, c in enumerate(self.poly) if j)
        ) / 2
        return {
            "M": mp.sign(h) * m,
            "chi": x * R,
            "dp": dp,
            "p": self.K2 + abs(h) + mp.log1p(mp.exp(-2 * abs(h))) - val / 2,
        }


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, default=46)
    p.add_argument("--modes", type=int, default=2)
    p.add_argument("--fresh", action="store_true")
    p.add_argument(
        "--field", nargs="*", default=["1e-30", "1e-5", ".01", ".2", "1", "5"]
    )
    args = p.parse_args()
    mp.dps = 90
    table = None
    if args.fresh:
        from inverse_generate import generate

        table = generate(args.n)
    print("Critical approximants (numerical values only)")
    for n in sorted(set([args.n] + [j for j in (16, 24, 32, 40) if j < args.n])):
        f = CriticalSeries(n, args.modes, table)
        print(
            n,
            "A_n/c_n",
            mp.nstr(f.a[n] / f.c[0][n], 15),
            "amplitude",
            mp.nstr(f.amplitude, 16),
        )
    for h in args.field:
        print(h, {k: mp.nstr(v, 16) for k, v in f.solve(h).items()})
