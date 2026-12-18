"""Angular recursion for the pressure and two kernels on binary words.

The first letter is the least significant bit. Inputs are rational Y=q^2
and optionally a prime. Only --check uses the saved pressure data.
"""

from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


class Angular:
    def __init__(self, Y, prime=0):
        if not 0 < Y < 1:
            raise ValueError("require 0 < Y < 1")
        if prime and (
            prime < 2 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1))
        ):
            raise ValueError("the modulus must be prime")
        if prime and (F(Y).numerator * F(Y).denominator) % prime == 0:
            raise ValueError("Y must be a unit in the field")
        self.p = prime
        self.Y = self.cast(Y)
        self.one = self.cast(1)
        self.P = [self.cast(0)]
        # Per-instance caches avoid cross-parameter dependencies.
        for name in ["inv", "rho", "moments", "raw", "correction", "ratio", "weight"]:
            setattr(self, name, lru_cache(None)(getattr(self, name)))

    def cast(self, v):
        a = F(v)
        return a.numerator * pow(a.denominator, -1, self.p) % self.p if self.p else a

    def red(self, x):
        return x % self.p if self.p else x

    def inv(self, n):
        return pow(n, -1, self.p) if self.p else F(1, n)

    def weight(self, e):
        return pow(self.Y, e, self.p) if self.p else self.Y**e

    def rho(self, t, k):
        # s_0 in low bit, s_1..s_t above it. v is the same word
        # with s_0 appended also at the right-hand end.
        if not 1 <= k <= t + 1:
            return ()
        rows = []
        for ss in combinations(range(t + 1), k):
            s = sum(1 << j for j in ss)
            v = s | ((s & 1) << (t + 1))
            turns = (s ^ (v >> 1)).bit_count()
            rows.append((s >> 1, v, k + turns // 2))
        return tuple(rows)

    def moments(self, n, t):
        # Transform the ring weight once. The input word enters only
        # through the subset of its marked sites that are also occupied.
        d = {}
        for k in range(1, min(n, t + 1) + 1):
            for u, v, b in self.rho(t, k):
                y = self.weight(b)
                if n != k:
                    y *= self.ratio(n - k, t + 2, v)
                j = u
                while True:
                    d[j] = d.get(j, 0) + y
                    if not j:
                        break
                    j = (j - 1) & u
        weights = [self.red((self.invY() - 1) ** k) for k in range(n + 1)]
        return {m: self.red(c * weights[m.bit_count()]) for m, c in d.items()}

    def invY(self):
        return pow(self.Y, -1, self.p) if self.p else self.one / self.Y

    def raw(self, n, t, w):
        if n == 0:
            return self.one
        d = self.moments(n, t)
        if not w:
            return d[0]
        z = d[0]
        if n == 1:
            return self.red(z + w.bit_count() * self.Y * (1 - self.Y))
        j = w
        while j:
            z += d.get(j, 0)
            j = (j - 1) & w
        return self.red(z)

    def correction(self, n, t, w=0):
        # log of raw. This uses only angular coefficients of order < n.
        z = n * self.raw(n, t, w)
        for i in range(1, n):
            z -= i * self.correction(i, t, w) * self.raw(n - i, t, w)
        return self.red(z * self.inv(n))

    def ratio(self, n, t, w):
        # [x^n] G(w), by exponentiating the log difference.
        if n == 0:
            return self.one
        if not w:
            return self.cast(0)
        if n == 1:
            return self.red(w.bit_count() * self.Y * (1 - self.Y))
        z = 0
        for i in range(1, n + 1):
            # The two unknown terms of the angular equation cancel here.
            z += (
                i
                * (self.correction(i, t, w) - self.correction(i, t, 0))
                * self.ratio(n - i, t, w)
            )
        return self.red(z * self.inv(n))

    def advance(self, check=True):
        n = len(self.P)
        u = self.correction(n, n, 0)
        p = self.red(self.correction(n, n + 1, 0) - u)
        self.P.append(p)
        if check:
            for t in (n + 2, n + 3):
                if self.red(self.correction(n, t, 0) - u - (t - n) * p):
                    raise ArithmeticError("nonconstant angular slope")
        return self.red(n * p)

    @staticmethod
    def bits(word):
        if any(b not in "01" for b in word):
            raise ValueError("expected a string of zeros and ones")
        return sum(int(b) << i for i, b in enumerate(word))

    def coefficient(self, n, word):
        """Coefficient of x^n in G, determined without knowing the pressure."""
        if n < 0 or (self.p and n >= self.p):
            raise ValueError("invalid order in this field")
        return self.ratio(n, len(word), self.bits(word))

    def kernels(self, n, w, v):
        """Order-n coefficients of the two limiting kernels K and Q."""
        pad = "0" * n
        return (
            self.coefficient(n, pad + w[::-1] + v + pad),
            self.coefficient(n, v + pad + w[::-1]),
        )

    def solve(self, n, check=True, report=None):
        if n < 1 or (self.p and n >= self.p):
            raise ValueError("order")
        while len(self.P) <= n:
            a = self.advance(check)
            if report:
                report(len(self.P) - 1, a)
        return [self.red(j * self.P[j]) for j in range(n + 1)]


if __name__ == "__main__":
    from argparse import ArgumentParser

    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--q", type=F, default=F(3, 5))
    ap.add_argument("--order", type=int, default=7)
    ap.add_argument("--prime", type=int, default=0)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if not 0 < args.q < 1:
        ap.error("require 0 < q < 1")
    alg = Angular(args.q**2, args.prime)
    a = alg.solve(args.order, args.check, lambda n, x: print(n, x, flush=True))
    if args.check:
        from corner_series import reference

        y = [alg.cast(c) for c in reference(args.q, args.order)]
        if y != a[: len(y)]:
            raise ArithmeticError("pressure reference mismatch")
        print(len(y) - 1, "matched")
    print("ratio", alg.ratio.cache_info())
