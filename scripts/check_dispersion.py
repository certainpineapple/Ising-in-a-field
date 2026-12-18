"""Finite-strip numerical check of axial dispersion, independent of the Schur expansion.

Run with python -B check_dispersion.py (requires mpmath).  This calculation
does not bound infinite-width errors or certify the asymptotic coefficients.
"""

from argparse import ArgumentParser
from fractions import Fraction

import mpmath as mp


def orbits(n):
    mask = (1 << n) - 1
    seen = set()
    ans = []
    for s in range(mask + 1):
        if s in seen:
            continue
        orbit = []
        while s not in seen:
            seen.add(s)
            orbit.append(s)
            s = ((s << 1) & mask) | (s >> (n - 1))
        ans.append(orbit)
    assert sum(map(len, ans)) == 2**n
    return ans


def roots(n, h, y, x, classes):
    """All eigenvalues of the ordinary normalized matrix in one sector."""
    mask = (1 << n) - 1
    use = [u for u in classes if (len(u) * h) % n == 0]
    k = 2 * mp.pi * h / n
    phases = [mp.exp(mp.j * k * b) for b in range(n)]
    vertical = [mp.sqrt(y) ** d for d in range(n + 1)]

    def weight(s):
        nxt = ((s << 1) & mask) | (s >> (n - 1))
        return mp.sqrt(x) ** s.bit_count() * y ** (mp.mpf((s ^ nxt).bit_count()) / 4)

    weights = [weight(u[0]) for u in use]
    mat = mp.matrix(len(use))
    for i, u in enumerate(use):
        for j, v in enumerate(use):
            avg = mp.fsum(
                phases[b] * vertical[(u[0] ^ t).bit_count()] for b, t in enumerate(v)
            )
            mat[i, j] = weights[i] * weights[j] * mp.sqrt(mp.mpf(len(u)) / len(v)) * avg
    if mp.norm(mat - mat.H) > mp.sqrt(mp.eps):
        raise ArithmeticError("The momentum block failed its Hermitian check.")
    return list(reversed(list(mp.eighe(mat, eigvals_only=True))))


def check(n, y, x):
    classes = orbits(n)
    alpha, beta = y * (1 - y), y * (1 - y) ** 2
    out = []
    for h in sorted({0, 1, n // 2}):
        spectrum = roots(n, h, y, x, classes)
        if h == 0:
            top = spectrum.pop(0)
        r1, r2 = spectrum[0] / top, spectrum[1] / top
        c = mp.cos(2 * mp.pi * h / n)
        first = 2 * y * (1 - 2 * y) + 2 * alpha * c
        second = y**2 * (19 * y**2 - 12 * y + 3 + 2 * (1 - y) * c)
        d1 = (r1 / (alpha * x) - 1 - first * x) / x**2
        d2 = (r2 / (beta * x * x) - 1 + 4 * y * y * x) / x**2 - second
        out.append((h, d1, d2))
    return out


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--y", type=Fraction, default=Fraction(1, 4))
    p.add_argument("--power", type=int, default=7, help="X = 10^(-power)")
    p.add_argument("--widths", nargs="+", type=int, default=[6, 7, 8])
    args = p.parse_args()
    if min(args.widths) < 6 or not 0 < args.y < 1 or args.power < 1:
        p.error("Require widths >= 6, 0 < y < 1 and power >= 1.")
    mp.mp.dps = max(65, 6 * args.power + 24)
    y = mp.mpf(args.y.numerator) / args.y.denominator
    x = mp.mpf(10) ** (-args.power)
    print(f"Y={args.y} X=1e-{args.power} precision={mp.mp.dps} decimal digits")
    print("n h d1 d2")
    for n in args.widths:
        for h, d1, d2 in check(n, y, x):
            print(n, h, mp.nstr(d1, 12), mp.nstr(d2, 12))


if __name__ == "__main__":
    main()
