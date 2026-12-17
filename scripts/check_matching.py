"""Finite checks of the first-zero comparison using exact coefficients."""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from intervals import decimal
from matching_turn import box, tensor, spins, root

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "matching.json"


def matching(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)

    def remove(nodes):
        if not nodes:
            return [1]
        i = min(nodes)
        rest = nodes - {i}
        p = [0] + remove(rest)
        for j in neighbors[i] & rest:
            for k, a in enumerate(remove(rest - {j})):
                p[k] -= a
        return p

    return remove(set(range(n)))


def compare(n, edges, t, order=None):
    if order is None:
        order = list(range(n))
    if sorted(order) != list(range(n)):
        raise ValueError("vertex order")
    u = [F(0)] * n
    c = tensor(n, edges, u)
    if c != matching(n, edges):
        raise ArithmeticError("matching polynomial")
    path = [root(c)]
    changes = []
    for i in order:
        u[i] = t
        b = tensor(n, edges, u)
        interval = root(b)
        if b == c:
            changes.append("identical")
        elif interval[0] > path[-1][1]:
            changes.append("strict")
        else:
            raise ArithmeticError(("no separation", i))
        c = b
        path.append(interval)
    if c != spins(n, edges, t):
        raise ArithmeticError("spin comparison")
    # atan(sqrt(t) b)/sqrt(t) <= b - t b^3/3 + t^2 b^5/5
    z = path[-1][1]
    if not (t * z * z < 1 and z - t * z**3 / 3 + t**2 * z**5 / 5 < path[0][0]):
        raise ArithmeticError("angular bound not certified on this graph")
    return dict(
        n=n,
        edges=[list(e) for e in edges],
        order=order,
        steps=changes,
        roots=[[decimal(lo, 18, False), decimal(hi, 18, True)] for lo, hi in path],
    )


def report():
    graphs = [
        box(1, 2),
        box(2, 2),
        (5, [(0, i) for i in range(1, 5)]),
        box(3, 2),
        box(3, 3),
    ]
    t = F(1, 60)
    return {
        "t": str(t),
        "bisections": 65,
        "graphs": [compare(n, edges, t) for n, edges in graphs],
    }


if __name__ == "__main__":
    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--write", action="store_true")
    args = pa.parse_args()
    obj = report()
    if args.write:
        REPORT.write_text(
            json.dumps(obj, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    if obj != json.loads(REPORT.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    for r in obj["graphs"]:
        print(
            r["n"],
            len(r["edges"]),
            r["roots"][0],
            r["roots"][-1],
            r["steps"].count("strict"),
        )
