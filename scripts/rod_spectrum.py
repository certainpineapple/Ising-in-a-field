"""Sum the horizontal lengths at fixed vertical order in the inverse equation.
Computations use only field operations. s and r denote s and s+g respectively.
"""

from fractions import Fraction


def subsets(mask):
    a = mask
    while a:
        a = (a - 1) & mask
        yield a


class Strip:
    """Plus boundaries in the transverse direction, vacuum eigenvalue and Boolean monomial coefficients."""

    def __init__(self, b, n, s, r):
        self.b = b
        self.o = s**0
        self.lam = [self.o]
        self.order = sorted(range(1, 1 << b), key=int.bit_count)
        self.f = {a: [] for a in self.order}
        self.f[0] = [self.o] + [0] * n
        self.mark = {a: [] for a in self.order}
        self.h = {}
        for a in self.order:
            cnt = (a & ~(a << 1)).bit_count()
            self.h[a] = s**cnt * r ** (a.bit_count() - cnt)
        self.into = {a: [] for a in [0] + self.order}
        for B in self.order:
            for a in subsets(B):
                self.into[a].append((B, (B ^ a).bit_count()))

    def extra(self, a, j):
        return sum((self.mark[B][j - k] for B, k in self.into[a] if k <= j), self.o * 0)

    def next_value(self, j):
        self.lam.append(self.extra(0, j))
        return self.lam[-1]

    def update(self, j, poww, n):
        for a in self.order:
            k = a.bit_count()
            if k + j > n:
                break
            sums = [sum(self.f[B][l] for B in subsets(a)) for l in range(j + 1)]
            rest = sums[j] + sum(
                poww[k][j - l] * (sums[l] + self.f[a][l]) for l in range(j)
            )
            shift = self.extra(a, j) - sum(
                self.lam[j - l] * self.f[a][l] for l in range(j)
            )
            h = self.h[a]
            f = (h * rest + shift) / (1 - h)
            self.f[a].append(f)
            self.mark[a].append(f - shift)


def solve(n, s, r, progress=None):
    """Return B=1+s+g+t+... through t^n. Requires r-s != 0."""
    one = s**0
    a, b = Strip(n, n, s, r), Strip(n - 1, n, s, r)
    W = [one]
    inv = [one]
    powers = [[one] for _ in range(2 * n + 1)]
    result = [1 + r]
    for j in range(n + 1):
        if j:
            z = a.next_value(j)
            b.next_value(j)
            W.append(z - sum(W[l] * b.lam[j - l] for l in range(j)))
            inv.append(-sum(inv[l] * W[j - l] for l in range(j)))
            result.append((inv[j] + r * (W[j] + W[j - 1])) / (r - s) ** j)
            if progress:
                progress(j, result[-1])
            if j == n:
                break
            powers[0].append(one * 0)
            for k in range(1, 2 * (n - j) + 1):
                powers[k].append(sum(powers[k - 1][j - l] * W[l] for l in range(j + 1)))
        for strip in (a, b):
            strip.update(j, powers[::2], n)
    return result


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=3)
    ap.add_argument("--symbolic", action="store_true")
    args = ap.parse_args()
    if args.symbolic:
        from sympy.polys.fields import field
        from sympy import QQ, factor

        K, s, r = field("s,r", QQ)
        solve(args.n, s, r, lambda j, f: print(j, factor(f.as_expr()), flush=True))
    else:
        print(solve(args.n, Fraction(1, 8), Fraction(1, 4)))
