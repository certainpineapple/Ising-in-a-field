"""Upper bounds on cold numerator freedom with field-resolved resonances."""

from math import gcd
from axis_recurrence import basis, cyclo
from numerator_freedom import left, bound
from spin_filter import refined_bound as previous
from spin_cost import order, frequency


def difference_order(b, v, q):
    j = v - b
    if q <= 2:
        # The leading effective Hamiltonian at -1 has only even b.
        # For the first differing layer, inversion forbids v-2 as well.
        return max(0, v - 3) if q == 2 and b % 2 else v - 1
    e = order(v, j, q)
    if e:
        # Two whole Laurent orders. Also use the first field-resolved
        # pole, plus the next when the highest one vanishes by parity.
        e = min(e, max(0, v - 2 * q + 1))
        if j < q - 2:
            d = v - frequency(q, j)
            e = min(e, max(0, d - int(d % 2 and (q % 2 == 0 or d < q))))
    return e


def layers(b, anchors=0, n0=0):
    if b < 2 or anchors < 0:
        raise ValueError((b, anchors))
    u = 2
    c, d, sign, L = left(b)
    E = [0] + [
        sum(e - 1 for i, j, f, e in basis(b) if cyclo(q // gcd(q, i)) == f)
        for q in range(1, b)
    ]
    for v in range(b + 1 + anchors, d - 2 * b + 1):
        low = max(L[b + v], n0 + 1, c - (b - 1) * (d - v - b - 1))
        width = c - u - 2 * low + 1
        if width <= 0:
            break
        req = [0] + [
            max(0, E[q] - (2 * b + u) * (q == 1) - difference_order(b, v, q))
            for q in range(1, b)
        ]
        degree = sum(req[q] * (len(cyclo(q)) - 1) for q in range(1, b))
        parity = -sign * (-1) ** (u + v + req[1])
        h = max(0, width - degree)
        yield v, width, req[1:], (h + h % 2 * parity) // 2


def refined_bound(b, anchors=0, n0=0):
    return sum(row[-1] for row in layers(b, anchors, n0))


if __name__ == "__main__":
    print("b old field_resolved two_orders add_chi2 add_chi2_and_chi4")
    for b in range(4, 14):
        print(b, bound(b), previous(b), *[refined_bound(b, j) for j in range(3)])
