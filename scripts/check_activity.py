"""Stepped boundary, rectangle enumeration, and polynomial inversion checks."""
import argparse
from functools import cache
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def step(Y, order, split):
    # The left ray has indices 0,-1,... and the right ray 1,2,...
    factors = [((), Y**2), ((0,), Y*(1-Y)), ((1,), Y*(1-Y)), ((0, 1), (1-Y)**2)]

    @cache
    def weighted(n, sites):
        if n < 0:
            return 0
        return sum(w * moment(n, tuple(sorted(set(sites).union(extra))))
                   for extra, w in factors)

    @cache
    def j(n):
        return 1 if n == 0 else weighted(n-1, ())

    @cache
    def moment(n, sites):
        if not sites:
            return int(n == 0)
        if len(sites) > n:
            return 0
        if split:
            for k in range(1, len(sites)):
                if sites[k] - sites[k-1] > n - len(sites) + 1:
                    return sum(moment(i, sites[:k]) * moment(n-i, sites[k:])
                               for i in range(k, n-len(sites)+k+1))
        if sites[0] > n:
            return moment(n, tuple(1-i for i in reversed(sites)))
        moved = tuple(i+1 for i in sites if i)
        plus = 0 if 0 in sites else moment(n, moved)
        return plus + weighted(n-1, moved) - sum(
            j(i) * moment(n-i, sites) for i in range(1, n-len(sites)+1))

    result = [j(n) for n in range(order+1)]
    for f in (weighted, moment, j):
        f.cache_clear()
    return result


def rectangle(order):
    # Histogram of powers of Y for each activity degree.
    sites = [(x, y) for y in range(order) for x in range(1-order, order)
             if y or x <= 0]
    star = [[0]*(2*k+1) for k in range(order+1)]
    plus = [[0]*(2*k+1) for k in range(order+1)]
    for k in range(order+1):
        for marks in combinations(sites, k):
            nodes = set(marks)
            bonds = sum(((x+1, y) in nodes) + ((x, y+1) in nodes) for x, y in nodes)
            star[k][2*k-bonds] += 1
            if (0, 0) not in nodes:
                plus[k][2*k-bonds] += 1
        require(sum(star[k]) == comb(len(sites), k), ("subset count", k))
    return star, plus


def evaluate(row, a, b, degree):
    return sum(c*a**k*b**(degree-k) for k, c in enumerate(row) if c)


def div_exact(value, n):
    q, r = divmod(value, n)
    require(r == 0, ("division", value, n))
    return q


def compare_tables(rows, inverse, a, b):
    # x -> b^2 x, Y -> a/b.  All subsequent calculations are integral.
    size = len(rows)-1
    d = [evaluate(row, a, b, 2*n) for n, row in enumerate(rows)]
    D = [sum(c*a**(n-k)*(b-a)**(n+k) for k, c in enumerate(row))
         for n, row in enumerate(inverse)]
    z = [1]
    for n in range(1, size+1):
        z.append(div_exact(-sum(d[i]*z[n-i] for i in range(1, n+1)), n))
    right = [1] + [0]*size
    power = [1] + [0]*size
    for i in range(1, size+1):
        for _ in range(2):
            power = [sum(power[k]*z[n-k] for k in range(n+1))
                     for n in range(size-i+1)]
        for n, v in enumerate(power):
            right[n+i] += D[i]*v
    require(right == [1] + [z[n]+b*b*z[n-1] for n in range(1, size+1)],
            ("state equation", a, b))
    return d


def read(name, key):
    return json.loads((ROOT / "data" / name).read_text(encoding="utf-8"))[key]


def check():
    rows = read("pressure46.json", "rows")
    inverse = read("inverse46.json", "B")
    require(len(rows) == len(inverse) == 47, "table sizes")
    for n in range(1, 47):
        cap = n-(isqrt(4*n-5)+1 if n > 1 else 0)
        require(len(rows[n]) <= 2*n+1 and len(inverse[n]) <= cap+1, ("degree", n))
        require(all(type(c) is int for c in rows[n]+inverse[n]), ("integral", n))
    for a in range(-46, 47):
        compare_tables(rows, inverse, a, 1)
    size, direct = 9, 4
    star, plus = rectangle(direct)
    results = {}
    for a, b in [(1, 4), (9, 25), (81, 100)]:
        d = compare_tables(rows, inverse, a, b)
        Y = F(a, b)
        J = step(Y, size, False)
        require(J == step(Y, size, True), ("split", Y))
        for n in range(direct+1):
            z_star = evaluate(star[n], Y, 1, 2*n)
            require(z_star == sum(J[i] * evaluate(plus[n-i], Y, 1, 2*(n-i))
                                  for i in range(n+1)), ("rectangle", Y, n))
        for n in range(1, size+1):
            require(n*J[n] == sum(F(d[i], b**(2*i))*J[n-i] for i in range(1, n+1)),
                    ("log derivative", Y, n))
        results[str(Y)] = [str(k) for k in J]
    return {"rectangle_order": direct, "subsets": sum(map(sum, star)),
            "step_order_with_and_without_split": size, "J_by_Y": results,
            "table_identity_order": 46, "integer_Y_range_inclusive": [-46, 46],
            "B_entries": sum(map(len, inverse[1:])),
            "negative_B_entries": sum(v < 0 for row in inverse[1:] for v in row)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = check()
    target = ROOT / "output/checks/activity.json"
    if args.write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")
    require(report == json.loads(target.read_text(encoding="utf-8")), "report mismatch")
    print("Activity and inversion checks passed.", {k: v for k, v in report.items() if k != "J_by_Y"})
