"""Independent discrete audit of the displaced paths in the rank manuscript.

A state uses positions 0,...,2r-1. The fastest possible history takes
everything to the right inside its causal triangle. For every reachable
terminal state keep path counts and the greatest number of local blocks
whose input or output differs from that history (capacity one).
"""
from collections import defaultdict


def target(r, depth):
    levels = 2 * depth - 1
    return (1 << (r - levels)) - 1 | sum(
        1 << i for i in range(r - levels + 1, r + levels, 2)
    )


def check(n):
    r = 2 * n - 1
    states = {(1 << r) - 1: (1, 0)}
    for t in range(1, r + 1):
        for site in range(r - t, r + t, 2):
            dest = defaultdict(lambda: (0, 0))
            for src, (count, bad) in states.items():
                pair = (src >> site) & 3
                for out in ((1, 2) if pair in (1, 2) else (pair,)):
                    new = src + ((out - pair) << site)
                    old, worst = dest[new]
                    dest[new] = (old + count,
                                 max(worst, bad + int((pair, out) != (1, 2))))
            states = dest
    print('depth', n, 'reachable', len(states))
    for s in range(1, n + 1):
        count, bad = states[target(r, s)]
        assert bad <= 4 * n * (n - s)
        assert count <= (1 << (4 * n * (n - s)))
        if n == s:
            assert (count, bad) == (1, 0)
        print('  target', s, 'histories', count, 'max changes', bad)


if __name__ == '__main__':
    for n in range(1, 6):
        check(n)
