"""Sparse graph and Euclidean placement for the pressure derivative.

The directed incidence matrix is specified by endpoints. Delete row 1.
The last column is the probe, scored t. Positions are sparse (axis, value)
pairs. No tensor-spectrum solver is assumed.
"""

from dataclasses import dataclass
from math import cos, exp, pi, sin


def torus(length):
    if length < 3:
        raise ValueError("use a simple square torus of side at least 3")
    return [
        (i, (i // length) * length + (i + 1) % length)
        if direction == 0
        else (i, (i + length) % (length * length))
        for i in range(length * length)
        for direction in (0, 1)
    ]


@dataclass
class Probe:
    rows: int
    dimensions: int
    columns: list

    def connects(self, direction):
        """Is the probe rejected by the positive-weight subgraph?"""
        if len(direction) != self.dimensions:
            raise ValueError("wrong direction length")
        parent = list(range(self.rows + 1))

        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i

        for u, v, point in self.columns[:-1]:
            if sum(a * direction[k] for k, a in point) > 0:
                parent[root(u)] = root(v)
        return root(0) == root(1)


def make_probe(n, edges, k, h):
    """One orthogonal spin coordinate and one independent plane per constraint."""
    if k < 0 or h < 0:
        raise ValueError("K and H must be nonnegative, flip spins for H < 0")
    columns = []
    vertex_count = 2
    dims = n

    def path(points):
        nonlocal vertex_count
        u = 0
        for index, x in enumerate(points):
            v = 1 if index == len(points) - 1 else vertex_count
            if v != 1:
                vertex_count += 1
            columns.append((u, v, x))
            u = v

    def plane(angle):
        nonlocal dims
        j, dims = dims, dims + 2
        return [
            (((j, s),), ((j, s * cos(angle)), (j + 1, s * sin(angle)))) for s in (1, -1)
        ]

    for i, j in edges:
        for first, second in plane(pi * exp(-2 * k)):
            for s in (1, -1):
                path([first, second, ((i, s),), ((j, -s),)])
    for i in range(n):
        for first, second in plane(pi * exp(-2 * h)):
            path([first, second, ((i, -1),)])
    columns.append((0, 1, ()))
    return Probe(vertex_count - 1, dims, columns)
