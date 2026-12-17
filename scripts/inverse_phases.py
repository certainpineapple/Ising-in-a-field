"""Finite algebraic equations with relative guarantees uniform in real field.
All certification arithmetic is rational. Field y = exp(-abs(H)).
The code handles both open phases. For K=Kc see inverse_uniform.py.
"""

from fractions import Fraction as F
from inverse_bounds import setup, tails, sqrt_down
from intervals import ln_bounds, decimal


def free_chi(q, L):
    """Free square of radius L. Sum C(0,x) and the transmission across all exit edges.
    Four integer channels, transfer divided by a common normalization.
    """
    q = F(q)
    if not 0 < q < 1 or L < 1:
        raise ValueError("free square parameters")
    w = 2 * L + 1
    N = 1 << w
    a, b = q.numerator, q.denominator
    weight = []
    for s in range(N):
        k = ((s ^ (s >> 1)) & (N // 2 - 1)).bit_count()
        weight.append(a**k * b ** (w - 1 - k))
    Z = [1] * N
    V = Z[:]
    T = [0] * N
    B = [0] * N
    for i in range(w):
        if i:
            for j in range(w):
                k = 1 << j
                for low in range(0, N, 2 * k):
                    for s in range(low, low + k):
                        for channel in [Z, V, T, B]:
                            x, y = channel[s], channel[s + k]
                            channel[s] = b * x + a * y
                            channel[s + k] = a * x + b * y
        for s in range(N):
            z = weight[s]
            M = w - 2 * s.bit_count()
            edge = (
                (M if i == 0 or i == w - 1 else 0) + 2 - 2 * ((s & 1) + (s >> (w - 1)))
            )
            Z[s] *= z
            if i == L and (s >> L) & 1:
                z = -z
            T[s] = z * (T[s] + V[s] * M)
            B[s] = z * (B[s] + V[s] * edge)
            V[s] *= z
    if sum(V) != 0:
        raise ArithmeticError("spin flip")
    return F(sum(T), sum(Z)), (1 - q) / (1 + q) * F(sum(B), sum(Z))


def chi_bounds(q, L):
    S, B = free_chi(q, L)
    return S, (S / (1 - B) if B < 1 else None)


def square_root_up(x, bits):
    return sqrt_down(x, bits) + F(1, 2**bits)


def cold_endpoint(q, bits=144):
    # V(1)=1/M_spont^2.
    x = 1 / (1 - (2 * q / (1 - q * q)) ** 4)
    l = sqrt_down(sqrt_down(x, bits), bits)
    h = square_root_up(square_root_up(x, bits), bits)
    return l, h


def poly(c, v):
    # sum_{n=1} c[n-1] v^(2n-1)
    a = 0
    for b in c[::-1]:
        a = a * v * v + b
    return a * v


def harmonic(lo, hi):
    if not 0 < lo <= hi:
        raise ArithmeticError("endpoint bracket")
    return 2 * lo * hi / (lo + hi), (hi - lo) / (hi + lo)


class Phase:
    def __init__(self, q, n=46, bits=144, L=0, table=None, zero_terms=8192):
        q = F(q)
        if bits < 32 or L < 0:
            raise ValueError("precision or square radius")
        self.q = q
        self.n = n
        self.cold = q * q + 2 * q < 1
        self.bits = bits
        packed = None if table is None else tuple(tuple(row) for row in table)
        (a, b), pairs, rho, g, A = setup(q, n, bits, True, packed, zero_terms)
        self.Jlo, self.Jhi = a, b
        self.A, self.rho = A, rho
        self.J = (a + b) / 2
        self.c = [(x + y) / 2 for x, y in pairs]
        self.mc = [(2 * j + 1) * z for j, z in enumerate(self.c)]
        self.rounding = (
            (b - a) + sum((2 * j + 1) * (y - x) for j, (x, y) in enumerate(pairs))
        ) / 2
        if self.cold:
            self.end = cold_endpoint(q, bits)
        else:
            # W(1)=2/chi. Independent bounds are intersected as available.
            low, high = F(0), b
            t = (1 - q) / (1 + q)
            if 3 * t < 1:
                low = max(low, 2 / (1 + 4 * t / (1 - 3 * t)))
            if L:
                cl, ch = chi_bounds(q, L)
                high = min(high, 2 / cl)
                if ch is not None:
                    low = max(low, 2 / ch)
            if A < 1:
                e = self.error(F(1))
                center = self.W(F(1))
                low = max(low, center - e)
                high = min(high, center + e)
            if low <= 0:
                raise ValueError("increase the free-square radius L")
            if high < low:
                raise ArithmeticError("empty chi intersection")
            self.end = low, high

    def W(self, v):
        return self.J - v * poly(self.mc, v)

    def error(self, v):
        D = tails(v, self.n, self.rho, self.A)[1]
        if D is None:
            raise ValueError("no derivative bound at this endpoint")
        return self.rounding + v * D

    def cut(self, r):
        if r == 0:
            lim = self.end[1] if self.cold else self.Jhi
            low = self.Jlo if self.cold else self.end[0]
            return harmonic(low, lim)
        if not 0 < r <= 1 or r == 1 and (self.cold or self.A == 1):
            raise ValueError("cut position")
        E = self.error(r)
        w = self.W(r)
        wl = max(w - E, (1 - r * r) * self.Jlo)
        wh = min(w + E, self.Jhi)
        if self.cold:
            wh = min(wh, (1 - r * r) * self.end[1])
        else:
            wl = max(wl, self.end[0])
        if wl > wh:
            raise ArithmeticError("monotonicity violated")
        if self.cold:
            const, e = harmonic(wl / (1 - r * r), self.end[1])
        elif r < 1:
            const, e = harmonic(self.end[0], wh)
        else:
            const, e = F(0), F(0)
        return const, max(e, E / wl)

    def optimize(self, grid=100):
        if grid < 1:
            raise ValueError("grid")
        best = None
        for j in range(grid + int(not self.cold and self.A < 1)):
            r = F(j, grid)
            C, e = self.cut(r)
            if best is None or e < best[0]:
                best = e, r, C
        self.e, self.r, self.C = best
        self.base = self.inner(self.r) if self.r else None
        return self

    def inner(self, v):
        z = 1 / v - 1
        return self.C * (z * (1 - v) if self.cold else z)

    def G(self, v):
        v = F(v)
        if v >= self.r:
            return self.inner(v)
        return (
            self.base
            + self.J * (1 / v - 1 / self.r)
            + poly(self.c, v)
            - poly(self.c, self.r)
        )

    def D(self, v):
        if v >= self.r and self.r < 1:
            return self.C * (1 / v - v if self.cold else 1 / v)
        return self.W(v) / v

    def solve(self, y, bits=100):
        y = F(y)
        if not 0 < y < 1:
            raise ValueError("field y")
        e = self.e
        target = (1 - y) ** 2 / y
        # Isolate the continuous integrated equation on one of its two pieces.
        lo, hi = F(0), F(1)
        if self.r and self.base > target:
            lo = self.r
        elif self.r:
            hi = self.r
        interior = hi <= self.r
        if bits < 1:
            raise ValueError("bisection precision")
        # Allow small roots at large fields and roots close to one at small fields.
        strong = max(0, y.denominator.bit_length() - y.numerator.bit_length())
        weak = max(0, (1 - y).denominator.bit_length() - (1 - y).numerator.bit_length())
        for _ in range(bits + strong + 2 * weak):
            v = (lo + hi) / 2
            if self.G(v) > target:
                lo = v
            else:
                hi = v
        if lo == 0:
            raise ArithmeticError("increase bisection precision for large H")
        # On each piece use actual signs of the stored head terms.
        if interior:
            if all(z >= 0 for z in self.c):
                dl, dh = self.W(hi) / hi, self.W(lo) / lo
            else:
                f = self.W(lo)
                err = (hi - lo) * sum(
                    abs(z) * (2 * i + 2) for i, z in enumerate(self.mc)
                )
                dl, dh = (f - err) / hi, (f + err) / lo
        else:
            dl = self.C * (1 / hi - hi if self.cold else 1 / hi)
            dh = self.C * (1 / lo - lo if self.cold else 1 / lo)
        if dl <= 0:
            raise ArithmeticError("increase bisection precision")
        d0, d1 = ln_bounds(1 / hi, bits)[0], ln_bounds(1 / lo, bits)[1]
        L, U = (1 - e) * d0, (1 + e) * d1
        ml, mh = (1 / y - y) / dh, (1 / y - y) / dl
        k = (1 + e) / (1 - e)
        loM = max(ml / k, (1 - y * y) / (1 + y * y))
        if self.cold:
            loM = max(loM, sqrt_down(1 / self.end[1], self.bits))
        hiM = min(mh * k, F(1))
        if loM > hiM:
            raise ArithmeticError("empty M")
        return dict(
            dp=(L, U),
            M=(loM, hiM),
            p=(
                ln_bounds(self.Jlo / self.q, bits)[0] + L,
                ln_bounds(self.Jhi / self.q, bits)[1] + U,
            ),
        )


if __name__ == "__main__":
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=F, default=F(1, 5))
    p.add_argument("--y", type=F, default=F(999999, 1000000))
    p.add_argument("--n", type=int, default=46)
    p.add_argument("--radius", type=int, default=0)
    p.add_argument("--grid", type=int, default=100)
    args = p.parse_args()
    f = Phase(args.q, args.n, L=args.radius).optimize(args.grid)
    print("q", f.q, "cold" if f.cold else "hot", "cut", f.r)
    print(
        "all h>0, dp rel <=",
        decimal(f.e / (1 - f.e), 28, True),
        "M rel <=",
        decimal(2 * f.e / (1 - f.e), 28, True),
    )
    for name, (x, y) in f.solve(args.y).items():
        print(name, decimal(x, 29, False), decimal(y, 29, True))
