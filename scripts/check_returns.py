"""Construct tiny return operators literally, and replay two exact coefficient checks."""

from fractions import Fraction
from itertools import product, permutations
from math import factorial, sqrt
from pathlib import Path
import argparse
import json

import numpy as np
from agler_sets import Pinned
from agler_walk import Walk, foata, square_moments
from test_agler import cases, graph


def matrix(g, q):
    """For each principal input compute the upward and downward passes at once."""
    labels = []
    nodes = []

    def branch(v, deleted, live, passive):
        k = len(nodes)
        m = len(live)
        size = 2 ** len(passive)
        where = slice(len(labels), len(labels) + size)
        labels.extend([v] * size)
        nodes.append(None)
        if not m:
            nodes[k] = (where, m, [])
            return k
        # Each tuple gives a J_0 or J_1 entry. Keep distinct histories.
        edges = []
        children = {}
        for j, order in enumerate(permutations(range(m))):
            for i in range(m):
                e, cycles, extra = foata(order, i)
                target = live[e]
                blocks = passive + tuple(tuple(live[a] for a in c) for c in cycles)
                hits = [b.count(target) for b in blocks]
                rest = [tuple(t for t in b if t != target) for b in blocks]
                for joins in product(*[(False, True) if h else (False,) for h in hits]):
                    key = (e, cycles, joins)
                    if key not in children:
                        forward = [u for u in g[target] if u not in deleted]
                        for b, join in zip(rest, joins, strict=True):
                            if join:
                                forward.extend(b)
                        kept = tuple(
                            b for b, join in zip(rest, joins, strict=True) if not join
                        )
                        children[key] = branch(
                            target, deleted | {target}, tuple(sorted(forward)), kept
                        )
                    child = nodes[children[key]][0]
                    for col, bits in enumerate(product((0, 1), repeat=len(passive))):
                        colors = bits + extra
                        for s in (0, 1):
                            a = 1.0
                            row = 0
                            for bit, h, join in zip(colors, hits, joins, strict=True):
                                if join:
                                    a *= sqrt(1 - q ** (2 * h)) if bit == s else 0
                                else:
                                    row = 2 * row + bit
                                    if bit == s:
                                        a *= q**h
                            if a:
                                edges.append((s, child.start + row, j, i, col, a))
        nodes[k] = (where, m, edges)
        return k

    branch(0, {0}, tuple(sorted(g[0])), ())
    identity = np.eye(len(labels))
    up, down = np.zeros_like(identity), np.zeros_like(identity)
    omega = sqrt(1 - q * q)
    for where, m, edges in reversed(nodes):
        if not m:
            up[where] = identity[where]
            continue
        n = factorial(m)
        y = np.zeros((n, m, where.stop - where.start, len(labels)))
        for s, r, j, i, col, a in edges:
            if s:
                y[j, i, col] += a * up[r]
        for j in range(n):
            main = identity[where] / sqrt(n)
            for i in range(m):
                main, y[j, i] = q * main + omega * y[j, i], omega * main - q * y[j, i]
            up[where] += main / sqrt(n)
        for s, r, j, i, col, a in edges:
            if not s:
                down[r] += a * y[j, i, col]
    down[0] = -up[0]
    return down, labels


def dense_test(g):
    q = 0.6
    s, labels = matrix(g, q)
    # Independent spin summation with a different complex activity at each vertex.
    z = np.array([0.19 + 0.06 * j + 0.07j * (j + 1) for j in g])
    plus = total = 0j
    for t in product((0, 1), repeat=len(g)):
        wt = q ** sum(t[i] != t[j] for i in g for j in g[i] if i < j)
        for i in g:
            if t[i]:
                wt *= z[i]
        total += wt
        if not t[0]:
            plus += wt
    identity = np.eye(len(labels))
    e = identity[0]
    r = np.linalg.solve(identity - z[labels, None] * s, e)
    residual = abs(r[0] - plus / total)
    sv = np.linalg.norm(s, 2)
    loss = 0
    v = e
    for _ in range(10):
        loss = max(loss, np.linalg.norm((identity - s.T @ s) @ v))
        v = s @ v
    if not (sv <= 1 + 1e-12 and residual < 1e-12 and loss < 1e-12):
        raise ArithmeticError((sv, loss, residual))
    return len(s)


def report():
    q = Fraction(3, 5)
    slow = Walk(q)
    walk = slow.moments(5)
    slow.clear()
    fast = Pinned(q)
    sets = fast.moments(10)
    if walk != sets[:6] or sets != square_moments(q, 10):
        raise ArithmeticError("return series disagrees")
    families = [
        ("isolated", cases()[0][0]),
        ("edge", graph(2, [(0, 1)])),
        ("parallel_pair", graph(2, [(0, 1), (0, 1)])),
        ("triangle", cases()[1][0]),
        ("triangle_with_parallel_edge", cases()[2][0]),
    ]
    return {
        "q": str(q),
        "mu_1_to_mu_10": [str(v) for v in sets[1:]],
        "walk_through": len(walk) - 1,
        "pinned_through": len(sets) - 1,
        "comparison": "negative of rows of pressure46 evaluated at Y = q^2",
        "pinned_states": fast.solve.cache_info().currsize,
        "dense_operator_dimensions": {name: dense_test(g) for name, g in families},
        "dense_tests": "floating point, threshold 1e-12 for contractivity violation, first ten cyclic defects and complex resolvent error",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="replace the recorded report"
    )
    args = parser.parse_args()
    file = Path(__file__).resolve().parents[1] / "output" / "checks" / "returns.json"
    result = report()
    if args.write:
        file.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    elif result != json.loads(file.read_text(encoding="utf-8")):
        raise SystemExit("report mismatch")
    print(json.dumps(result, indent=2))
