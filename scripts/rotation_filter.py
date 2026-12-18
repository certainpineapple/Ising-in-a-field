"""Real rotation filter for the square-lattice field Ising model, free boundaries.

The four color classes are E,N,W,S as viewed from the black sublattice.
The functions with minuscule boxes below are for identity checks only.
"""

from itertools import combinations
import math
import numpy as np


class Grid:
    def __init__(self, w, h):
        self.w, self.h, self.n = w, h, w * h
        self.edges = []
        for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            for x in range(w):
                for y in range(h):
                    if (x + y) % 2 == 0 and 0 <= x + dx < w and 0 <= y + dy < h:
                        i = x + w * y
                        self.edges.append((i, i + dx + w * dy))
        self.faces, self.marks = [], []
        for y in range(h - 1):
            for x in range(w - 1):
                i = x + w * y
                vertices = {i, i + 1, i + w, i + w + 1}
                self.faces.append(
                    [
                        j
                        for j, (a, b) in enumerate(self.edges)
                        if a in vertices and b in vertices
                    ]
                )
                self.marks.append(i + 1 if (x + y) % 2 == 0 else i + w)

    def boundary(self, F):
        out = set()
        for i in F:
            out.symmetric_difference_update(self.faces[i])
        return sorted(out)

    def rotation(self, K, signs):
        q = math.exp(-2 * K)
        r = math.sqrt(-math.expm1(-4 * K))
        u = np.eye(self.n)
        for (i, j), sgn in zip(self.edges, signs, strict=True):
            x, y = u[:, i], u[:, j]
            u[:, i], u[:, j] = q * x - sgn * r * y, sgn * r * x + q * y
        return u

    def determinant(self, K, H, signs):
        u = self.rotation(K, signs)
        z = np.exp(-2 * np.broadcast_to(H, (self.n,)))
        return np.linalg.det(np.eye(self.n) + z[:, None] * u)

    def sign_representatives(self):
        # All bottom horizontal edges and all vertical edges are a spanning tree.
        free = [
            j
            for j, (x, y) in enumerate(self.edges)
            if x // self.w == y // self.w and min(x, y) >= self.w
        ]
        assert len(free) == len(self.faces)
        for i in range(1 << len(free)):
            s = np.ones(len(self.edges))
            for j, e in enumerate(free):
                s[e] = 1 - 2 * ((i >> j) & 1)
            yield s

    def spins_and_weights(self, K, H):
        spins = 1.0 - 2 * ((np.arange(1 << self.n)[:, None] >> np.arange(self.n)) & 1)
        h = np.broadcast_to(H, (self.n,))
        logw = (spins - 1) @ h
        for i, j in self.edges:
            logw += K * (spins[:, i] * spins[:, j] - 1)
        return spins, np.exp(logw)

    def loop_coefficient(self, K, H, F, data=None):
        spins, weights = self.spins_and_weights(K, H) if data is None else data
        h = np.broadcast_to(H, (self.n,))
        idx = [self.marks[i] for i in F]
        edges = self.boundary(F)
        keep = np.ones(len(weights), bool)
        for j in edges:
            a, b = self.edges[j]
            keep &= spins[:, a] == spins[:, b]
        changed = np.exp(-2 * (spins[keep][:, idx] @ h[idx]))
        return (-math.expm1(-4 * K)) ** (len(edges) / 2) * np.sum(
            weights[keep] * changed
        )


def evaluate(grid, K, H):
    signs = list(grid.sign_representatives())
    values = np.array([grid.determinant(K, H, s) for s in signs])
    spin_data = grid.spins_and_weights(K, H)
    error = 0.0
    for m in range(len(grid.faces) + 1):
        for f in combinations(range(len(grid.faces)), m):
            parity = np.prod(np.asarray(signs)[:, grid.boundary(f)], axis=1)
            predicted = grid.loop_coefficient(K, H, f, spin_data)
            error = max(error, abs(values @ parity / len(signs) - predicted))
    return values, spin_data[1].sum(), error


if __name__ == "__main__":
    for w, h in [(2, 2), (3, 2), (3, 3), (4, 3)]:
        for K, H in [(math.log(2) / 2, math.log(2) / 2), (0.44, 0.1)]:
            g = Grid(w, h)
            v, d, e = evaluate(g, K, H)
            print(w, h, K, H, "#signs", len(v), "max error", e)
            print(
                "spin, mean, max/mean, relative second moment",
                d,
                v.mean(),
                v.max() / d,
                np.mean(v * v) / (d * d),
            )
