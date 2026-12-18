"""Integer response tables and dimension bounds."""

import unittest
from math import factorial
import numpy as np
import spin_cost as sc
from spin_filter import refined_bound, bound
from spin_refine import reduced, quotient
from axis_recurrence import cyclo
from loop_core import droplet
from fractions import Fraction as F
from hashlib import sha256
from spin_physical import build, read, isotropic


def coupling(a):
    n = len(a)
    r = [F(0)]
    for k in range(1, n):
        r.append((F(k == 1) - sum(r[u] * r[k - 1 - u] for u in range(k))) / k)
    f = [F(0)] * n
    for x in reversed(a):
        f = [F(x)] + [sum(f[i] * r[k - i] for i in range(k)) for k in range(1, n)]
    return f


def digest(L):
    return sha256(" ".join(map(str, L)).encode("ascii")).hexdigest()


def product(*factors):
    out = np.array([1], dtype=object)
    for f in factors:
        out = np.convolve(out, np.asarray(f, dtype=object))
    return out.tolist()


def residue(row, j, q, b):
    N, D = row
    h = q // (2 * j)
    n = sc.frequency(q, j)
    d = b - n
    e = d + 1
    c = cyclo(q)
    z = quotient([1] + [0] * (q - 1) + [-1], c)
    for _ in range(e):
        D = quotient(D, c)
        if D is None:
            return droplet(q, d, 0)[-1] == 0
    # Compare cross-products over Z[r]/C_q, without modular evaluation.
    t = 2 * h * (h + 1) if j == 1 else 4 * h * h
    w = 0 if j == 1 else 4 * h
    factor = factorial(2 * j) * 2 ** (2 * j * h) * droplet(q, d, 0)[-1]
    L = product(N, *([z] * e + [[1, 0, -1]] * t + [[1, 1]] * w))
    R = product(D, [0] * t + [factor], *([[-1, 1]] * w))
    diff = [0] * max(len(L), len(R))
    for i, x in enumerate(L):
        diff[i] += x
    for i, x in enumerate(R):
        diff[i] -= x
    return quotient(diff, c) is not None


class PhysicalTests(unittest.TestCase):
    def test_small(self):
        table = read()
        for row in build(6, extra=3)["rows"]:
            self.assertEqual(table[row["j"], row["b"]], (row["N"], row["D"]))

    def test_exact_poles(self):
        table = read()
        T, gaps = reduced(table)
        self.assertEqual(
            [len(T[1, b][1]) - 1 for b in range(13)],
            [1, 2, 4, 4, 10, 8, 18, 20, 26, 28, 34, 36, 46],
        )
        self.assertEqual(
            [len(T[2, b][1]) - 1 for b in range(13)],
            [3, 4, 6, 6, 14, 14, 24, 24, 36, 38, 52, 50, 72],
        )
        self.assertEqual(gaps, [(2, 7, [4]), (2, 11, [5])])
        self.assertEqual(isotropic(T, 12, 1), isotropic(table, 12, 1))
        self.assertEqual(isotropic(T, 12, 2), isotropic(table, 12, 2))
        for j, q in ((1, 3), (1, 5), (2, 4)):
            for b in range(sc.frequency(q, j), 13):
                self.assertTrue(residue(T[j, b], j, q, b), (j, q, b))

    def test_literature(self):
        hashes = [
            "0f51881760c4412279a932c1e5bb0ae157d16d888954803f8bf631c72a1b4da7",
            "8a50e832a186ea02b01590494e614aee6e50308d588480210e211940586ad310",
        ]
        for j in (1, 2):
            series = coupling(isotropic(read(), 12, j))
            self.assertEqual(digest(series[: 28 - 2 * j]), hashes[j - 1])

    def test_layers(self):
        rows = [
            (0, 0, 0, 0),
            (19, 16, 14, 9),
            (106, 94, 91, 85),
            (413, 394, 389, 377),
            (1171, 1119, 1114, 1101),
            (2845, 2780, 2773, 2753),
            (6086, 5960, 5953, 5932),
            (12425, 12257, 12246, 12218),
        ]
        for b, row in enumerate(rows, 5):
            self.assertEqual((bound(b), *(refined_bound(b, a) for a in range(3))), row)


if __name__ == "__main__":
    unittest.main()
