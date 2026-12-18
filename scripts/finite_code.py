"""Finite binary code spectral differences. See the local probability construction.

Labels j and -j mean placements m*e_j and -m*e_j in R^(m+1).
Both codes have one extra column at 0 on the edge (0,1).
The second code has a duplicate of that bit at e_(m+1).
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

from local_exterior import Builder, conjunction, disjunction, negate
from evaluate_local import rational_cap


class RationalBuilder(Builder):
    def __init__(self, sites, q, z, boundary=None, cap=None):
        q, z = Q(q), Q(z)
        if not (0 < q < 1 and 0 < z <= 1):
            raise ValueError("require 0 < q < 1 and 0 < z <= 1")
        if cap is None:
            cap = lambda e, k, h: rational_cap(e, q, z)
        super().__init__(sites, 0, 0, cap=cap, boundary=boundary)
        self.q, self.z = q, z

    def leaf_probability(self, v):
        a = self.z * self.q ** self.pinned[v]
        return a / (1 + a)

    def ignore_probability(self):
        return self.q


def less_than(bits, bound):
    """Boolean formula for an unsigned integer in big-endian bit order."""
    if bound <= 0:
        return False
    if bound >= 1 << len(bits):
        return True
    f = False
    for j, b in enumerate(reversed(bits)):
        op = disjunction if bound & (1 << j) else conjunction
        f = op(-b, f)
    return f


class FairBits:
    """A common binary source for all events with these rational coins."""

    def __init__(self, probabilities):
        self.count = 0
        self.rules = [None]
        self.valid_mass = Q(1)
        valid = []
        for p in probabilities:
            a, b = p.numerator, p.denominator
            if (b & (b - 1)) == 0:
                n = b.bit_length() - 1
            else:
                n = (4 * len(probabilities) * b - 1).bit_length()
            h = (1 << n) // b
            bits = list(range(self.count + 1, self.count + n + 1))
            self.count += n
            self.rules.append(less_than(bits, h * a))
            valid.append(less_than(bits, h * b))
            self.valid_mass *= Q(h * b, 1 << n)
        if not self.count:
            self.count = 1
        self.valid = conjunction(*valid)
        self.available = conjunction(
            *(disjunction(i, -i) for i in range(1, self.count + 1))
        )

    def expand(self, f):
        if type(f) is bool:
            return f
        if type(f) is int:
            return self.rules[f] if f > 0 else negate(self.rules[-f])
        op, args = f
        if op == "not":
            return negate(self.expand(args))
        return op, tuple(self.expand(x) for x in args)

    def graph(self, event):
        # Availability is essential when the Gaussian cut is at a positive level.
        f = conjunction(self.available, self.valid, self.expand(event))
        graph = CodeGraph(self.count, 2, [])
        graph.add(f, 0, 1)
        return graph


@dataclass
class CodeGraph:
    axes: int
    vertices: int
    edges: list

    def new_vertex(self):
        self.vertices += 1
        return self.vertices - 1

    def add(self, f, u, v, invert=False):
        if type(f) is bool:
            # Within the availability event, a tautology is always true.
            self.add(("or" if f else "and", (1, -1)), u, v, invert)
        elif type(f) is int:
            self.edges.append((u, v, -f if invert else f))
        else:
            op, args = f
            if op == "not":
                self.add(args, u, v, not invert)
            elif (op == "and") != invert:
                for j, arg in enumerate(args):
                    w = v if j == len(args) - 1 else self.new_vertex()
                    self.add(arg, u, w, invert)
                    u = w
            else:
                for arg in args:
                    self.add(arg, u, v, invert)

    def columns(self, copy=False):
        """Sparse (GF(2) support, signed axis, distance) triples, deleting row 1."""
        for u, v, j in self.edges:
            yield tuple(i for i in (u, v) if i != 1), j, self.axes
        yield (0,), 0, 0
        if copy:
            yield (0,), self.axes + 1, 1

    def connected(self, values, threshold=0):
        parent = list(range(self.vertices))

        def root(x):
            while x != parent[x]:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for u, v, j in self.edges:
            if self.axes * values[abs(j) - 1] * (1 if j > 0 else -1) > threshold:
                parent[root(u)] = root(v)
        return root(0) == root(1)

    def angular_fraction(self):
        """Exact Gamma divided by the universal factor D_m, for small m."""
        if self.axes > 20:
            raise ValueError("explicit orthant enumeration restricted to 20 axes")
        return Q(
            sum(self.connected(x) for x in product((-1, 1), repeat=self.axes)),
            1 << self.axes,
        )


def harmonic_factor(m):
    """Numerical D_m for demonstration only. The physical ratio cancels it."""
    import mpmath as mp

    return mp.sqrt(2 * mp.pi) * mp.quad(
        lambda t: mp.erfc(t / mp.sqrt(2)) / 2 * mp.erfc(t / (m * mp.sqrt(2))) ** m,
        [0, 1, mp.inf],
    )


if __name__ == "__main__":
    # Two sites, three positive pins per site. One attempt to allow enumeration.
    b = RationalBuilder({(0, 0), (1, 0)}, Q(2, 3), Q(27, 56), cap=lambda *_: 1)
    out = b.sample()
    fb = FairBits(b.probabilities)
    graphs = [fb.graph(f) for f in (out.ok, out.negative[0, 0])]
    factor = harmonic_factor(fb.count)
    print("axes", fb.count, "valid", fb.valid_mass, "D", factor)
    mass = [g.angular_fraction() for g in graphs]
    for g, p in zip(graphs, mass):
        print(
            "rows",
            g.vertices - 1,
            "columns",
            len(g.edges) + 1,
            "Gamma/D",
            p,
            "Gamma",
            factor * p.numerator / p.denominator,
        )
    print("conditional probability", mass[1] / mass[0])
