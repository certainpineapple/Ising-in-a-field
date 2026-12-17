"""Signed two-field amplitudes from the untransformed column on q rows."""

from math import gcd

from spin_cost import cost
from spin_jet import verify


def samples():
    for p, g in [(65521, 17), (1009, 11)]:
        for q in (4, 8, 12):
            for j in range(1, q // 2):
                if gcd(j, q) == 1:
                    yield (p, g, q, j)
    for q, j in [(6, 1), (10, 1), (10, 3)]:
        yield (65521, 17, q, j)
    yield (1009, 11, 6, 1)
    yield (65521, 17, 14, 1)


def results():
    for p, g, q, j in samples():
        jet = verify(q, p, g, j, small=True)
        yield (p, g, q, j, cost(q, 2), jet[2])


if __name__ == "__main__":
    print("p g q j P R2")
    for row in results():
        print(*row, flush=True)
