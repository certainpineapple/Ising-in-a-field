"""Local scored exteriors for the ferromagnetic square lattice.

The graph construction takes only K, H, the finite set of unpinned sites and
the trial caps. No partition function is used to specify its columns.
By default missing neighbours are pinned to +. Coordinates are (x,y) with
lexicographic order on (y,x). For the pressure keep only the future.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import ceil, cos, exp, expm1, log, log1p, pi, sin, sqrt

from pressure_probe import Probe


def region(radius, future):
    return frozenset(
        (x, y)
        for x in range(-radius, radius + 1)
        for y in range(-radius, radius + 1)
        if not future or (y, x) >= (0, 0)
    )


def bonds(sites):
    return [
        (u, v)
        for u in sorted(sites)
        for v in ((u[0] + 1, u[1]), (u[0], u[1] + 1))
        if v in sites
    ]


def pins(sites):
    count = {u: 4 for u in sites}
    for u, v in bonds(sites):
        count[u] -= 1
        count[v] -= 1
    return count


def boundary_pins(sites, future, wired):
    """Pin all past neighbours, then choose plus/free on the distant rim."""
    if wired:
        return pins(sites)
    return {
        (x, y): sum(
            future and (y + j, x + i) < (0, 0)
            for i, j in ((0, 1), (0, -1), (1, 0), (-1, 0))
        )
        for x, y in sites
    }


def divide(sites):
    """Cut the bounding box through its midlines, omitting empty parts."""
    x, y = zip(*sites)
    a, b = (min(x) + max(x)) // 2, (min(y) + max(y)) // 2
    parts = {}
    for u in sorted(sites):
        key = (u[0] > a, u[1] > b)
        parts.setdefault(key, set()).add(u)
    return [frozenset(p) for p in parts.values()]


def seam(sites, children):
    side = {u: i for i, c in enumerate(children) for u in c}
    return [(u, v) for u, v in bonds(sites) if side[u] != side[v]]


def trial_cap(edge_count, k, h):
    """Estimate the analytic cap in floating point. Use rational_cap for proofs."""
    z = exp(-2 * h)
    b = 1 - (-expm1(-2 * k)) * 2 * z / (1 + z) ** 2
    return ceil(2 * log(8) * b ** (-edge_count))


def safe_cap(edge_count, k, h):
    """Integer-only larger cap valid at every K >= 0 and H >= 0."""
    return 5 * 2**edge_count


# An internal formula is True/False, a signed atom ID, or (operation, args).
# Repeated IDs use the very same Euclidean plane.
def conjunction(*args):
    if any(x is False for x in args):
        return False
    a = tuple(x for x in args if x is not True)
    return ("and", a) if len(a) > 1 else (a[0] if a else True)


def disjunction(*args):
    if any(x is True for x in args):
        return True
    a = tuple(x for x in args if x is not False)
    return ("or", a) if len(a) > 1 else (a[0] if a else False)


def negate(f):
    if type(f) is bool:
        return not f
    if type(f) is int:
        return -f
    return ("not", f)


@dataclass
class Output:
    ok: object
    # The negative flags are false when this sample failed.
    negative: dict


def first_success(trials):
    if len(trials) == 1:
        return trials[0]
    mid = len(trials) // 2
    a, b = first_success(trials[:mid]), first_success(trials[mid:])
    return Output(
        disjunction(a.ok, b.ok),
        {
            v: disjunction(a.negative[v], conjunction(negate(a.ok), b.negative[v]))
            for v in a.negative
        },
    )


class Builder:
    def __init__(self, sites, k, h, cap=safe_cap, boundary=None):
        if not sites or k < 0 or h < 0:
            raise ValueError("nonempty region, K >= 0, H >= 0 required")
        self.sites, self.k, self.h, self.cap = sites, k, h, cap
        self.pinned = pins(sites) if boundary is None else boundary
        self.probabilities = []

    def coin(self, p):
        self.probabilities.append(p)
        return len(self.probabilities)

    def leaf_probability(self, v):
        a = exp(-2 * (self.h + self.pinned[v] * self.k))
        return a / (1 + a)

    def ignore_probability(self):
        return exp(-2 * self.k)

    def sample(self, sites=None):
        if sites is None:
            sites = self.sites
        if len(sites) == 1:
            v = next(iter(sites))
            return Output(True, {v: self.coin(self.leaf_probability(v))})
        children = divide(sites)
        edges = seam(sites, children)

        def trial():
            outputs = [self.sample(c) for c in children]
            negative = {v: f for out in outputs for v, f in out.negative.items()}
            tests = [out.ok for out in outputs]
            for i, j in edges:
                x, y = negative[i], negative[j]
                tests.append(
                    disjunction(
                        self.coin(self.ignore_probability()),
                        conjunction(x, y),
                        conjunction(negate(x), negate(y)),
                    )
                )
            ok = conjunction(*tests)
            return Output(ok, {v: conjunction(ok, f) for v, f in negative.items()})

        count = self.cap(len(edges), self.k, self.h)
        if count < 1:
            raise ValueError("need at least one trial")
        return first_success([trial() for _ in range(count)])

    def probe(self, event):
        """One probe edge, selected at score 0 exactly when event holds.

        True and false constants use a common extra complementary pair.
        Conjunction is a chain, disjunction is parallel composition.
        Build the graph of the complement since the probe tests disconnection.
        """
        points = [None]
        for j, p in enumerate(self.probabilities):
            theta = pi * p
            points.append(
                (((2 * j, 1.0),), ((2 * j, cos(theta)), (2 * j + 1, sin(theta))))
            )
        extra = 2 * len(self.probabilities)
        columns = []
        vertices = 2

        def edge(u, v, x, positive):
            columns.append((u, v, x if positive else tuple((j, -a) for j, a in x)))

        def new_vertex():
            nonlocal vertices
            vertices += 1
            return vertices - 1

        def add(f, u, v, inv):
            if type(f) is bool:
                x = ((extra, 1.0),)
                if f != inv:
                    edge(u, v, x, True)
                    edge(u, v, x, False)
                else:
                    w = new_vertex()
                    edge(u, w, x, True)
                    edge(w, v, x, False)
            elif type(f) is int:
                x, y = points[abs(f)]
                opposite = (f > 0) != inv
                for s in (True, False):
                    w = new_vertex()
                    edge(u, w, x, s)
                    edge(w, v, y, s != opposite)
            else:
                op, args = f
                if op == "not":
                    add(args, u, v, not inv)
                elif (op == "and") != inv:
                    for j, a in enumerate(args):
                        w = v if j == len(args) - 1 else new_vertex()
                        add(a, u, w, inv)
                        u = w
                else:
                    for a in args:
                        add(a, u, v, inv)

        add(event, 0, 1, True)
        columns.append((0, 1, ()))
        return Probe(vertices - 1, extra + 1, columns)


def sector_error(columns, copies):
    """Numerical value of the bound for a maximizing sector (unit placements)."""
    width = sqrt(4 * pi * log(columns))
    return min(1.0, columns * sqrt(width * log1p(copies) / (2 * copies)))


def recover(success, joint, k, h, future):
    """Project the inferred negative-spin probability onto the physical range."""
    if success <= 0:
        raise ValueError("success must be positive")
    a = min(0.5, max(0.0, joint / success))
    return 2 * k + h - log1p(-a) if future else 1 - 2 * a
