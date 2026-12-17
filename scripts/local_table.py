"""Construct universal Bernstein rows from the local recurrence alone.
The optional --check imports the inverse polynomials after construction.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from local_growth import Growth


def recover(n):
    """At q=1/(1+j), the tilted degree-4n polynomial has integer argument j."""
    if type(n) != int or n < 1:
        raise ValueError("n")
    tables = [[] for _ in range(n + 1)]
    for j in range(4 * n + 1):
        q = Q(1, 1 + j)
        engine = Growth(q)
        f = engine.F(n)
        for k, val in enumerate(f):
            if j <= 4 * k:
                s = val * (4 * (1 + j) ** 4) ** k
                if s.denominator != 1:
                    raise ArithmeticError("nonintegral value")
                tables[k].append(s.numerator)
        engine.root.cache_clear()
        engine.bond.cache_clear()
        engine.weight.cache_clear()
    for k, vals in enumerate(tables):
        row = [0] * len(vals)
        falling = [1]
        factorial = 1
        for r in range(len(row)):
            c, rem = divmod(vals[0], factorial)
            if rem:
                raise ArithmeticError("Newton divisibility")
            for i, v in enumerate(falling):
                row[i] += v * c
            falling = [a - r * b for a, b in zip([0] + falling, falling + [0])]
            factorial *= r + 1
            vals = [b - a for a, b in zip(vals, vals[1:])]
        if min(row) < 0:
            raise ArithmeticError("negative coefficient")
        tables[k] = row
    return tables


def gamma(row):
    n = (len(row) - 1) // 4
    return [Q(v, comb(2 * n, n) * comb(4 * n, j)) for j, v in enumerate(row)]


def critical_index(n):
    # floor(4n*(2-sqrt(2))), avoiding any floating-point rounding.
    return 8 * n - isqrt(32 * n * n) - 1 if n else 0


if __name__ == "__main__":
    from argparse import ArgumentParser

    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--check", action="store_true")
    ap.add_argument(
        "--stored",
        action="store_true",
        help="only display critical coordinates of the existing rows",
    )
    args = ap.parse_args()
    if args.check and not 1 <= args.n <= 46:
        ap.error("comparison requires an order between 1 and 46")
    if args.stored and args.check:
        ap.error("checking requires a fresh local construction")
    if args.stored:
        from bernstein_law import from_pressure, series_table

        rows = from_pressure(series_table())
    else:
        rows = recover(args.n)
    if args.check:
        from bernstein_law import from_inverse, load_table

        if rows != from_inverse(load_table()[: args.n + 1]):
            raise ArithmeticError("tensor input differs")
        print("independent comparison, entries", sum(map(len, rows)))
    print("n index gamma scaled_gamma")
    for n in sorted({1, 2, 3, 4, 5, 10, 15, 20, 25, 30, 35, 40, 45, len(rows) - 1}):
        if 0 < n < len(rows):
            r = critical_index(n)
            c = gamma(rows[n])[r]
            print(n, r, float(c), float(c) * n ** (1 / 30))
