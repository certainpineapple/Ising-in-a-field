"""Read the high-area coefficients from the exact strip polynomials."""
from fractions import Fraction as F

from polynomials import series_table


def amplitude(n):
    p = [1] + [0]*n
    for _ in range(4):
        for k in range(1, n+1):
            for i in range(k, n+1):
                p[i] += p[i-k]
    return [sum(p[i-j*j] for j in range(-n, n+1) if j*j <= i)
            for i in range(n+1)]


if __name__ == "__main__":
    rows = series_table()
    expected = amplitude(5)
    count = 0
    for r in range(1, 7):
        for k in range(r):
            area = r*r-k
            coefficient = F(rows[area][2*r], area)
            if coefficient != expected[k]:
                raise ArithmeticError((r, k, coefficient, expected[k]))
            count += 1
    print(count, "near-square coefficients agree through half-perimeter 12.")
    print("Stable coefficients:", expected)
