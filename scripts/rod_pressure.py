"""High area coefficients of the physical log pressure."""

from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt


@lru_cache(None)
def V(b, L):
    """[x^L] (1-x^b)^(2b-2)/prod_{i=1}^{b-1} (1-x^i)^4."""
    if L < 0:
        return 0
    c = [1] + [0] * L
    for j in range(1, min(b, L + 1)):
        for _ in range(4):
            for k in range(j, L + 1):
                c[k] += c[k - j]
    return sum((-1) ** u * comb(2 * b - 2, u) * c[L - u * b] for u in range(L // b + 1))


def four(L):
    return V(L + 1, L) if L >= 0 else 0


def pressure(a, b, L):
    if a < 1 or b < 1 or L < 0:
        return 0
    if min(a, b) == 1:
        return int(L == 0)
    if L > a + b - 2:
        raise ValueError("outside the band")
    ans = V(a, L) + V(b, L) - four(L)
    if L == a + b - 2:
        return ans - boundary(a, b)
    return ans


def boundary(a, b):
    if min(a, b) == 2:
        return Fraction(3 * (max(a, b) ** 2 - 1), 2)
    return (a + 1) * (b + 1)


def brute(a, b, L):
    from rod_shapes import stacks

    n = a * b - L
    if min(a, b) < 2 or n <= (a - 1) * (b - 1) + 1:
        raise ValueError("multiple clusters possible")

    def placed(a, b, cap):
        return stacks(b, cap, a, (a - 1) * (b - 1) + 2).get((n, a), 0)

    return (
        placed(a, b, a)
        - placed(a, b, a - 1)
        + placed(b, a, b - 1)
        - placed(b, a, b - 2)
    )


def total(m, k):
    if m < 3 or not 0 <= k <= m - 3 + int(m >= 4):
        raise ValueError("outside the band")
    area = m * m // 4 - k
    return sum(pressure(a, m - a, a * (m - a) - area) for a in range(1, m))


@lru_cache(None)
def theta(parity, k):
    if k < 0:
        return 0
    r = isqrt(k)
    return sum(four(k - j * (j + parity)) for j in range(-r - 1, r + 1))


def expanded(m, k):
    if m < 3 or not 0 <= k <= m - 3 + int(m >= 4):
        raise ValueError("outside the band")
    r, e = divmod(m, 2)
    return (
        theta(e, k)
        - 2 * (m + 1) * theta(1 - e, k - r)
        - 8 * sum(theta(1 - e, j) for j in range(k - r))
        - ((1 + e) * boundary(r, r + e) if k == m - 2 else 0)
    )


def check_rectangles(order=10):
    """Strong field log derivative by rectangles. Includes overlapping clusters."""
    from directional_inverse import generate, log_table

    data = generate(order, log_table)
    seen = boundary_cases = 0
    for a in range(2, order + 1):
        for b in range(2, a + 1):
            for L in range(a + b - 1):
                n = a * b - L
                if n > order:
                    continue
                val = data[n].get((n - b, n - a), 0)
                if n * pressure(a, b, L) != val:
                    raise ArithmeticError((a, b, L, val, n * pressure(a, b, L)))
                seen += 1
                boundary_cases += int(L == a + b - 2)
    return seen, boundary_cases


def check(limit=12):
    from pressure_inverse import series_table

    tab = series_table()
    cnt = 0
    for a in range(2, limit + 1):
        for b in range(2, a + 1):
            for L in range(a + b - 2):
                val = pressure(a, b, L)
                if val != brute(a, b, L):
                    raise ArithmeticError((a, b, L, val))
                cnt += 1
    old = allk = 0
    for m in range(3, 2 * limit + 1):
        for k in range(m - 2 + int(m >= 4)):
            n = m * m // 4 - k
            z = expanded(m, k)
            if z != total(m, k):
                raise ArithmeticError((m, k, z, "theta"))
            allk += 1
            if n < len(tab):
                if tab[n][m] != n * z:
                    raise ArithmeticError((m, k, n, z, tab[n][m]))
                old += 1
    return cnt, allk, old


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--size", type=int, default=12)
    print("shapes theta saved", *check(ap.parse_args().size))
    for m in (6, 7, 10, 11, 20, 21):
        print(m, [expanded(m, k) for k in range(m - 1)])
