"""One common activity per three-block junction, or per center spin.

Index ports in the lower-left, upper-left, lower-right, upper-right
order for the corners. Then the two lower and two upper incoming bits.
"""

from math import exp, log
from functools import partial
from brick_series import INTERNAL, density
from sparse_brick import rectangle


def radii(q, z):
    a = z * (q + z) / (1 + q * z)
    return a, a * (2 * q + a)


def local_table(q, z):
    """The two-bit bridge is evaluated at the block holding the two leaves."""
    raw = []
    for mask in range(256):
        z0, m = 0, 0
        center = [(mask >> j) & 1 for j in range(4)]
        received = [(mask >> j) & 1 for j in range(4, 8)]
        for leaves in range(16):
            free = [(leaves >> j) & 1 for j in range(4)]
            s = (
                center[0],
                free[0],
                free[1],
                center[2],
                center[1],
                free[2],
                free[3],
                center[3],
            )
            cuts = sum(s[i] != s[j] for i, j in INTERNAL)
            cuts += sum(x != y for x, y in zip(received, free))
            cuts += (received[0] != received[1]) + (received[2] != received[3])
            value = q**cuts * z ** sum(s)
            z0 += value
            m += (8 - 2 * sum(s)) * value
        raw.append((z0, m))
    W, t = raw[0]
    table = [(f / W, (g - f * (t / W)) / W) for f, g in raw]
    table[0] = (W / W, 0 * W)
    return W, t / W / 8, table.__getitem__


def junctions(w, h, grouped=True, periodic=False):
    """The link center runs left-right. Its two leaves lie in one other row."""

    def at(i, j):
        return (i % w) + w * (j % h)

    for j in range(h):
        for i in range(w if periodic else w - 1):
            a, b = at(i, j), at(i + 1, j)
            for upper in (0, 1):
                y = j + 2 * upper - 1
                if not periodic and not 0 <= y < h:
                    continue
                c = at(i + 1 - upper, y)
                first = (1 << (12 * a + 2 + upper)) | (1 << (12 * c + 6 - 2 * upper))
                second = (1 << (12 * b + upper)) | (1 << (12 * c + 7 - 2 * upper))
                yield (
                    (a, b, c),
                    ((first, 1), (second, 1), (first | second, 1 if grouped else 2)),
                )


def junction_rectangle(w, h, n, norm, grouped=True, limit=None, stats=None):
    return rectangle(
        w, h, n, norm, limit=limit, stats=stats, events=junctions(w, h, grouped)
    )


def evaluate(K, H, n, grouped=True, limit=None):
    if not K > 0 or H == 0:
        raise ValueError("requires K>0 and H!=0")
    q, z = exp(-2 * K), exp(-2 * abs(H))
    rate = radii(q, z)[int(grouped)]
    if rate >= 1:
        raise ValueError("the grouped bound requires A*(2*q+A)<1, use grouped=False")
    W, M0, norm = local_table(q, z)
    calc = partial(junction_rectangle, grouped=grouped, limit=limit)
    coeff = density(n, norm, calc)
    p = 2 * K + abs(H) + log(W) / 8 + sum(a for a, _ in coeff)
    m = M0 + sum(b for _, b in coeff)
    tail = rate ** (n + 1) / (1 - rate)
    return (
        p,
        m if H > 0 else -m,
        tail / ((4 if grouped else 2) * (n + 1)),
        2 * M0 * tail,
    )


if __name__ == "__main__":
    for K, H in ((1, 0.4), (1.4, 0.8), (0.45, 0.7)):
        print("K,H", K, H)
        for n in (1, 2, 3):
            print(n, evaluate(K, H, n))
