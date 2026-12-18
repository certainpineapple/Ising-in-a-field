"""Sharper physical pole bounds and exact reduction of spin12.json."""

from spin_physical import physical_order, read, denominator
from axis_recurrence import cyclo


def improved_order(b, j, q):
    e = physical_order(b, j, q)
    if q == 2 and b % 2:
        return max(0, b - 3)
    if q >= 3 and j == 1 and q % 2 and b % 2 and b < (q * q - 1) // 2 + q:
        return 0
    if j == 2 and q == 3 and b == 5:
        # The derivative of the order-five linear response is regular.
        return 2
    return e


def quotient(f, g):
    """Exact integer division, with None indicating a nonzero remainder."""
    d = len(f) - len(g)
    if d < 0:
        return None
    a = list(f)
    out = [0] * (d + 1)
    assert g[-1] in (-1, 1)
    for i in range(d, -1, -1):
        t = a[i + len(g) - 1] * g[-1]
        out[i] = t
        for l, v in enumerate(g):
            a[i + l] -= t * v
    return None if any(a) else out


def reduce_row(b, j, N, D):
    assert D == denominator(b, j)
    extra = []
    for q in range(1, b // 2 + 3):
        e = physical_order(b, j, q)
        for i in range(e):
            v = quotient(N, cyclo(q))
            if v is None:
                break
            N = v
            D = quotient(D, cyclo(q))
            assert D is not None
            if e - i <= improved_order(b, j, q):
                extra.append(q)
        else:
            i = e
        assert e - i <= improved_order(b, j, q), (b, j, q, e, i)
    return N, D, extra


def reduced(table):
    out = {}
    gaps = []
    for (j, b), (N, D) in table.items():
        A, B, extra = reduce_row(b, j, N, D)
        if extra:
            gaps.append((j, b, extra))
        out[j, b] = A, B
    return out, gaps


if __name__ == "__main__":
    T, G = reduced(read())
    for j in (1, 2):
        print("reduced degrees", 2 * j, [len(T[j, b][1]) - 1 for b in range(13)])
    print("extra cancellations (j,b,cyclotomic indices)", G)
