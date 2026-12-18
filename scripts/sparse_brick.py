"""Exact sparse sectors of the shared labels in brick_series.

Work is counted in ring operations. This reference implementation favors
auditable sparse dictionaries, not speed. No small floating entries are pruned.
"""

from itertools import combinations, product
from math import isqrt
from brick_series import bonds, mul


def add(table, key, pair):
    if key in table:
        a, b = table[key]
        table[key] = a + pair[0], b + pair[1]
    else:
        table[key] = pair


def join(a, b):
    return tuple(i + j for i, j in zip(a, b, strict=True))


def choices(length):
    """Central gaps indexed by number of columns/rows to their left/below."""
    lo = (length + 3) // 4
    count = length - 2 * lo + 1
    m = 1 << (count.bit_length() - 1)
    start = lo + (count - m) // 2
    return list(range(start, start + m))


def selector(length, path):
    """Binary comparisons for a single candidate. Values are left minus right."""
    gaps = choices(length)
    weights = {j: [] for j in range(length)}
    left = []
    while len(gaps) > 1:
        half = len(gaps) // 2
        take_left = path < gaps[half]
        left.append(take_left)
        for j in weights:
            weights[j].append(int(j in gaps[:half]) - int(j in gaps[half:]))
        gaps = gaps[:half] if take_left else gaps[half:]
    assert gaps == [path]
    return {j: tuple(v) for j, v in weights.items()}, tuple(left)


def accepts(left, counts):
    return all((c <= 0) == s for s, c in zip(left, counts, strict=True))


def options(edges, budget, score_width):
    """Each nonzero sector sets all its incident ports at once."""
    for t in range(min(budget, len(edges)) + 1):
        for subset in combinations(edges, t):
            for state in product(*(item[1] for item in subset)):
                key = (0,) * score_width
                flags = 0
                for (_, _, weight), (mask, cost) in zip(subset, state, strict=True):
                    flags |= mask
                    key = join(key, tuple(v * cost for v in weight))
                if key[0] <= budget:
                    yield flags, key


def sweep(cells, edges, fixed, budget, k, norm):
    """Eliminate in row order, retaining just the open bits and the counters."""
    forward = {i: [] for i in cells}
    for edge in edges:
        forward[min(edge[0])].append(edge)
    states = {(0, (0,) * k): (1, 0)}
    for i in cells:
        shift = 12 * i
        own = ((1 << 12) - 1) << shift
        out = sorted(options(forward[i], budget, k), key=lambda x: x[1][0])
        new = {}
        for (front, key), weight in states.items():
            for mask, increment in out:
                if key[0] + increment[0] > budget:
                    break
                part = front | mask
                local = norm(((part | fixed) & own) >> shift)
                add(new, (part & ~own, join(key, increment)), mul(weight, local))
        states = new
    assert all(not front for front, _ in states)
    return {key: val for (_, key), val in states.items()}


def rectangle(w, h, n, norm, limit=None, stats=None, events=None):
    """Normalized partition polynomial through n and its magnetic derivative.

    In a recursive call, key[0] counts internal activation cost, then come
    ancestor comparisons. Boundary flags were already charged at the parent.
    """
    if min(w, h) < 1 or n < 0:
        raise ValueError("positive rectangle dimensions required")
    if limit is None:
        limit = max(2, isqrt(n))
    if limit < 1:
        raise ValueError("positive leaf width required")

    def solve(x0, y0, lx, ly, edges, fixed, budget, k):
        if stats is not None:
            stats["nodes"] = stats.get("nodes", 0) + 1
        if max(lx, ly) <= limit or not budget or not edges:
            cells = [y * w + x for y in range(y0, y0 + ly) for x in range(x0, x0 + lx)]
            return sweep(cells, edges, fixed, budget, k, norm)
        horizontal = lx >= ly
        length = max(lx, ly)
        gaps = choices(length)

        def coordinate(i):
            return i % w - x0 if horizontal else i // w - y0

        total = {}
        for gap in gaps:
            charge, left = selector(length, gap)
            size = k + len(left)
            A, B, seam = [], [], []
            for sites, states, key in edges:
                coords = tuple(map(coordinate, sites))
                a, b = min(coords), max(coords)
                assert b - a <= 1
                update = charge[b] if a != b else charge[0]
                group = A if b < gap else B if a >= gap else seam
                group.append((sites, states, key + update))
            if horizontal:
                xa, xb = (x0, y0, gap, ly), (x0 + gap, y0, lx - gap, ly)
            else:
                xa, xb = (x0, y0, lx, gap), (x0, y0 + gap, lx, ly - gap)
            for flags, key0 in options(seam, budget // len(gaps), size):
                if stats is not None:
                    stats["sectors"] = stats.get("sectors", 0) + 1
                rem = budget - key0[0]
                ta = solve(*xa, A, fixed | flags, rem, size)
                tb = solve(*xb, B, fixed | flags, rem, size)
                for ka, pa in ta.items():
                    temp = join(key0, ka)
                    for kb, pb in tb.items():
                        if temp[0] + kb[0] > budget:
                            continue
                        key = join(temp, kb)
                        if accepts(left, key[k:]):
                            add(total, key[:k], mul(pa, pb))
        return total

    if events is None:
        events = [
            ((i, j), (((1 << (12 * i + p)) | (1 << (12 * j + q)), 1),))
            for i, p, j, q in bonds(w, h)
        ]
    indexed = [(sites, states, (1,)) for sites, states in events]
    out = solve(0, 0, w, h, indexed, 0, n, 1)
    return [out.get((j,), (0, 0)) for j in range(n + 1)]
