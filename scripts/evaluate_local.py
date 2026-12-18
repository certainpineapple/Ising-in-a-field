"""Exact local exterior slope ratios via block factorization.

No determinant tensors are materialized. The two probabilities use the
same conditional output law. Rows of spin bits are only used to integrate
the independent angular cells in each block, not to construct the graph.
"""

from fractions import Fraction as Q
from math import prod
from argparse import ArgumentParser

from local_exterior import divide, region, boundary_pins, seam
from strip_bounds import half_log, decimal_end


def weight(sites, boundary, q, z, root_negative=False):
    """Sum normalized weights over a block, with only original external pins."""
    a, b = q.numerator, q.denominator
    c, d = z.numerator, z.denominator
    xs, ys = zip(*sites)
    xmin, xmax, ymin, ymax = min(xs), max(xs), min(ys), max(ys)
    size = 1 << (xmax - xmin + 1)
    row = [1] + [0] * (size - 1)
    scale = 1
    for y in range(ymin, ymax + 1):
        for x in range(xmin, xmax + 1):
            mask = 1 << (x - xmin)
            vertex = x, y
            if vertex not in sites:
                if (x, y - 1) in sites:
                    for i in range(size):
                        if i & mask:
                            row[i - mask] += row[i]
                            row[i] = 0
                continue
            up, left = (x, y - 1) in sites, (x - 1, y) in sites
            plus, minus = d * b ** boundary[vertex], c * a ** boundary[vertex]
            scale *= plus * b ** (int(up) + int(left))
            if root_negative and vertex == (0, 0):
                plus = 0
            for start in range(0, size, 2 * mask):
                for j in range(start, start + mask):
                    u, v = row[j], row[j + mask]
                    if up:
                        pos, neg = b * u + a * v, a * u + b * v
                    else:
                        pos = neg = u + v
                    if left:
                        if j & (mask >> 1):
                            pos, neg = a * pos, b * neg
                        else:
                            pos, neg = b * pos, a * neg
                    row[j], row[j + mask] = pos * plus, neg * minus
    return Q(sum(row), scale)


def rational_cap(e, q, z):
    b = 1 - (1 - q) * 2 * z / (1 + z) ** 2
    return int(-(-Q(21, 5) / b**e // 1))


def directed_power(x, n, up, bits=120):
    """Outward rounding for x**n in [0,1]."""
    assert 0 <= x <= 1 and n >= 0
    unit = 1 << bits
    bias = unit - 1 if up else 0
    b = -(-x * unit // 1) if up else x * unit // 1
    a = unit
    while n:
        if n & 1:
            a = (a * b + bias) // unit
        b = (b * b + bias) // unit
        n >>= 1
    return Q(a, unit)


def block(sites, boundary, q, z):
    w = weight(sites, boundary, q, z)
    if len(sites) == 1:
        return w, Q(1), Q(1), 1
    children = divide(sites)
    parts = [block(c, boundary, q, z) for c in children]
    e = len(seam(sites, children))
    m = rational_cap(e, q, z)
    lo, hi = [w * prod(p[index] / p[0] for p in parts) for index in (1, 2)]
    assert 0 < lo <= hi <= 1
    s0 = 1 - directed_power(1 - lo, m, True)
    s1 = 1 - directed_power(1 - hi, m, False)
    assert Q(7, 8) <= s0 <= s1 <= 1
    return w, s0, s1, m * (e + sum(p[3] for p in parts))


def compute(r, future, q, z, wired=True):
    sites = region(r, future)
    boundary = boundary_pins(sites, future, wired)
    w, s0, s1, count = block(sites, boundary, q, z)
    a = weight(sites, boundary, q, z, True) / w
    assert 0 < a <= Q(1, 2)
    if future:
        value = 1 / (q * q * z * (1 - a) ** 2)
    else:
        value = 1 - 2 * a
    return (s0, s1), (a * s0, a * s1), count, value


def bracket(r, future, q, z):
    """Rational enclosure for exp(2p) if future, m otherwise."""
    wired = compute(r, future, q, z, True)[-1]
    free = compute(r, future, q, z, False)[-1]
    lo, hi = (wired, free) if future else (free, wired)
    assert lo <= hi
    return lo, hi


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--q", type=Q, default=Q(1, 2))
    p.add_argument("--z", type=Q, default=Q(1, 2))
    p.add_argument("--radius", type=int, nargs="+", default=[1, 2, 3, 4])
    p.add_argument("--bracket", action="store_true")
    args = p.parse_args()
    if not 0 < args.q < 1 or not 0 < args.z < 1 or min(args.radius) < 0:
        p.error("need 0 < q,z < 1, radius >= 0")
    print(
        "R obs lower upper"
        if args.bracket
        else "R obs coins success_lo success_hi joint_lo joint_hi value_lo value_hi"
    )
    for r in args.radius:
        for future in (True, False):
            func = half_log if future else decimal_end
            if args.bracket:
                lo, hi = bracket(r, future, args.q, args.z)
                print(
                    r,
                    "p" if future else "m",
                    func(lo, False, 16),
                    func(hi, True, 16),
                    flush=True,
                )
                continue
            s, u, n, val = compute(r, future, args.q, args.z)
            print(
                r,
                "p" if future else "m",
                n,
                *(
                    decimal_end(y, bool(i), 12)
                    for pair in (s, u)
                    for i, y in enumerate(pair)
                ),
                func(val, False, 15),
                func(val, True, 15),
                flush=True,
            )
