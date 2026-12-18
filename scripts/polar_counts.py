"""Sufficient scalar counts, exact integral enclosure and conditional layer bounds."""

from fractions import Fraction as F

from polar_area import known
from polar_rebuild import need, needs
from polar_filter import refined_bound, previous


def ratio(n):
    # g(t) = d+1 - d^2 t on [1/(2d+1),1/(2d-1)].
    result = F(1, 2)
    for d in range(1, n + 1):
        right = F(2 * d - 1, d * d + d - 1)
        left = F(2 * d + 1, d * d + 3 * d + 1)
        result += (right**2 - left**2) / (8 * d * d)
    return result, result + left**3 / (4 * (2 * n + 1))


def validate():
    lower, upper = ratio(1000)
    assert F("0.586336746685") < lower < upper < F("0.586336746687")
    print("ratio enclosed by 0.586336746685 and 0.586336746687")
    rows = []
    for b in range(2, 13):
        row = (
            needs(b, 0) * (b - 1),
            needs(b, 2) * (b - 1),
            sum(need(b, j) for j in range(b - 1)),
            sum(known(b, j) for j in range(b - 1)),
        )
        rows.append(row)
        print(b, *row)
    totals = tuple(map(sum, zip(*rows)))
    assert totals == (1012, 532, 317, 38)
    print("totals", *totals)
    layers = [
        (previous(b), refined_bound(b), refined_bound(b, 2)) for b in range(6, 13)
    ]
    assert layers == [
        (16, 11, 7),
        (94, 85, 79),
        (394, 374, 362),
        (1119, 1087, 1074),
        (2780, 2727, 2705),
        (5960, 5881, 5858),
        (12257, 12137, 12105),
    ]
    print("conditional dimensions", layers)


if __name__ == "__main__":
    validate()
