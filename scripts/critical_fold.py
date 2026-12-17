"""Use the saved 46-order tensor data at the exact square-lattice critical point."""

from fractions import Fraction as Q
from math import comb, isqrt
from pressure_inverse import series_table
from fold_field import field_coefficients, enforce
from intervals import ln_bounds, decimal
from inverse_zero import log_integral_factor
from majority_envelope import select_support


def critical_data(n=46, bits=640):
    # Y = q_c^2 = 3-2 sqrt(2). Keep pairs until the very last operation.
    S = 1 << bits
    root = isqrt(2 * S * S)

    def iv(a, b):
        t, u = Q(root * b, S), Q((root + 1) * b, S)
        return a + min(t, u), a + max(t, u)

    table = series_table()
    if not 1 <= n < len(table):
        raise ValueError("order")
    pairs = []
    for row in table[: n + 1]:
        a = b = 0
        for r in reversed(row):
            a, b = 3 * a - 4 * b + r, 3 * b - 2 * a
        pairs.append((a, b))
    d = []
    for j in range(n + 1):
        c = comb(2 * j, j)
        a = c - 2 * sum(comb(2 * j, j + i) * pairs[i][0] for i in range(1, j + 1))
        b = -2 * sum(comb(2 * j, j + i) * pairs[i][1] for i in range(1, j + 1))
        lo, hi = iv(a, b)
        d.append((lo / c, hi / c))
    low, high = zip(*d)
    if not all(
        1 >= high[j - 1] >= low[j - 1] >= high[j] >= low[j] > 0 for j in range(1, n + 1)
    ):
        raise ArithmeticError("critical data")
    coeffs = field_coefficients(low, high)
    for j, (a, b) in enumerate(pairs[1:], 1):
        l, h = iv(a, b)
        if max(l, coeffs[j][0]) > min(h, coeffs[j][1]):
            raise ArithmeticError("transform")
    return low, high, iv(3, -2)


def print_pair(name, v, places=11):
    a, b = v
    print(
        name, decimal(a, places, False), decimal(b, places, True), "width", float(b - a)
    )


def run(n=46, verbose=True):
    result = {}

    def pair(label, v):
        if verbose:
            print_pair(label, v)

    low, high, (Y0, Y1) = critical_data(n)
    b = lambda j: Q(comb(2 * j, j), 4**j)
    a = lambda j: b(j) / (2 * j)
    L = n + 1
    gl, gh = -ln_bounds(Y1, 160)[1] / 2, -ln_bounds(Y0, 160)[0] / 2
    # v^2=1 at the critical point. The prefactor lies in [1+Y0,1+Y1].
    pref0 = log_integral_factor(1 + Y0, Q(1), 65536, 115)[0]
    pref1 = log_integral_factor(1 + Y1, Q(1), 65536, 115)[1]
    p0, p1 = ln_bounds(pref0, 110)[0], ln_bounds(pref1, 110)[1]
    c0, c1 = ln_bounds(2, 145)
    c0 -= sum(a(j) for j in range(1, L))
    c1 -= sum(a(j) for j in range(1, L))
    r0 = p0 - sum((1 - low[j]) * a(j) for j in range(1, L)) - (1 - low[n]) * c1
    r1 = p1 - sum((1 - high[j]) * a(j) for j in range(1, L)) - (1 - high[n]) * c0
    if not (0 < c0 <= c1 and 0 < r0 <= r1 < low[n] * c0):
        raise ArithmeticError("infeasible mass bounds")
    if verbose:
        print("order", n)
    pair("d_N", (low[n], high[n]))
    pair("rho/c_L", (r0 / (high[n] * c1), r1 / (low[n] * c0)))
    for X in (Q(9, 10), Q(4, 5), Q(3, 4), Q(1, 2)):
        t = (1 - X) / (1 + X)
        x = 1 - t * t
        hl, hh = -ln_bounds(X, 130)[1] / 2, -ln_bounds(X, 130)[0] / 2
        r = X**L
        data = {"p": (gl + hl, gh + hh + X), "M": (t, Q(1)), "chi": (Q(0), Q(1) / t)}
        data = enforce(data, low, high, (X, X), (gl + hl, gh + hh))
        if verbose:
            print(
                "X",
                X,
                "h",
                float(hl),
                "relative M polynomial bound",
                float(2 * r + r * r),
            )
        for key, v in data.items():
            pair(key, v)
        pair("delta p", (data["p"][0] - gh - p1, data["p"][1] - gl - p0))
        # Compare to the width attainable using only the majority constraints.
        k, cl, ch, vl, vh, yl, yh, pl, ph, _, _ = select_support(
            L, x, t, r0 / high[n], 90, 100000
        )
        if k >= 100000 or r0 <= 0:
            raise ArithmeticError("support outside limit")
        clx = ln_bounds(1 + X, 120)[0] - sum(a(j) * x**j for j in range(1, L))
        # Any point with index <=k and mean rho is not automatically feasible.
        # Use a certified mixture of L and j, where c_j <= rho.
        j = k + 2
        _, cj0, cj, _, vj, *_ = select_support(j, x, t, Q(1), 90, j)
        if cj * high[n] >= r0:
            raise ArithmeticError("raise j")
        # Difference in sup and this mixture is exactly
        # (D*c_L-r)/(c_L-c_j) * (c_j*C_L(x)/c_L-C_j(x)).
        if not (0 < cj0 <= cj < c0 and clx > 0 and cj0 * clx > vj * c1):
            raise ArithmeticError("signed factors")
        w = (low[n] * c0 - r1) / (c1 - cj0) * (cj0 * clx / c1 - vj)
        if w <= 0:
            raise ArithmeticError("width")
        if verbose:
            print("j", j, "pressure width majority lower bound", decimal(w, 14, False))
        result[X] = (data, j, w)
    return result


if __name__ == "__main__":
    run()
