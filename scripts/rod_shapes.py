"""Independent finite count of the outer band by overlapping intervals (no poles)."""

from collections import defaultdict
from functools import lru_cache
from math import comb


@lru_cache(None)
def intervals(width):
    return [(i, j, j - i) for i in range(width) for j in range(i + 1, width + 1)]


@lru_cache(None)
def stacks(b, cap, limit, minimum):
    """Count b rows, each one interval, placed in a strip of width cap.
    Counts are indexed by (area, number of vertical runs).
    """
    if cap <= 0 or cap * b < minimum:
        return {}
    states = {
        (i, j, l, l): 1 for i, j, l in intervals(cap) if l + (b - 1) * cap >= minimum
    }
    for m in range(2, b + 1):
        nxt = defaultdict(int)
        for (i, j, h, v), c in states.items():
            for p, q, l in intervals(cap):
                if h + l + (b - m) * cap < minimum:
                    continue
                overlap = min(q, j) - max(p, i)
                if overlap <= 0:
                    continue
                u = v + l - overlap
                if u <= limit:
                    nxt[p, q, h + l, u] += c
        states = nxt
    sums = defaultdict(int)
    for (_, _, h, v), c in states.items():
        sums[h, v] += c
    return dict(sums)


def orientation(a, b, n, cap):
    # For a shape of width w the number of translations in the strip is
    # max(0,cap+1-w). A first difference selects w<=cap once.
    def placed(m):
        data = stacks(b, m, a, (a - 1) * (b - 1) + 2)
        return sum(
            comb(n - v, a - v) * (data.get((n - 1, v), 0) - data.get((n, v), 0))
            for v in range(1, a + 1)
        )

    return placed(cap) - placed(cap - 1)


def count(a, b, d):
    if min(a, b) < 2 or d < 0:
        raise ValueError("a,b>=2,d>=0")
    n = a + b + d
    if n - 1 <= (a - 1) * (b - 1) + 1:
        raise ValueError("multiple clusters possible")
    return orientation(a, b, n, a) + orientation(b, a, n, b - 1)


def check(size):
    from rod_band import coefficient, closed

    checks = 0
    for b in range(2, size + 1):
        for a in range(b, size + 1):
            for L in range(min(a + b - 3, (a - 1) * (b - 1)) + 1):
                d = (a - 1) * (b - 1) - L
                v, w = coefficient(a, b, d), count(a, b, d)
                if v != w or v != closed(a, b, d) or v <= 0:
                    raise ArithmeticError((a, b, d, v, w))
                checks += 1
    return checks


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--size", type=int, default=8)
    print("matched", check(parser.parse_args().size))
