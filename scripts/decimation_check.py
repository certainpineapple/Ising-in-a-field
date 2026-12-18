"""Rational checks for the three-coupling obstruction in the sublattice decimation test."""

from fractions import Fraction as Q

from dyadic_witness import activity


def exponential(x):
    """Outward rational bounds for exp(x), x >= 0."""
    a, b = activity(x / 2)
    return 1 / b, 1 / a


def hyperbolic(x):
    """Bounds for cosh, sinh, tanh on the positive real axis."""
    a, b = exponential(x)
    return (
        ((a + 1 / a) / 2, (b + 1 / b) / 2),
        ((a - 1 / a) / 2, (b - 1 / b) / 2),
        ((a * a - 1) / (a * a + 1), (b * b - 1) / (b * b + 1)),
    )


def check(condition):
    if not condition:
        raise ArithmeticError("a certificate inequality failed")


def certificate():
    a, b, step = Q("0.436"), Q("0.445"), Q(1, 250)
    check(hyperbolic(2 * (a + step))[1][1] < 1 < hyperbolic(2 * (b - step))[1][0])
    c2, _, t2 = hyperbolic(2 * a)
    c4, _, _ = hyperbolic(4 * a)
    check(max(4 / c2[0] ** 2, 16 / c4[0] ** 2) < Q("2.027"))
    check(c2[0] > exponential(Q("0.3399"))[1])
    check(c4[0] / c2[1] > exponential(Q("0.7409"))[1])
    check(2 * hyperbolic(2 * b)[2][1] < Q("1.4228"))
    check(4 * hyperbolic(4 * b)[2][1] - 2 * t2[0] < Q("2.3741"))
    check(exponential(Q(1))[0] > Q("2.718"))
    curvature = Q("2.027") / 2 + 2 / Q("2.718") * (
        Q("1.4228") ** 2 / Q("0.3399") + Q("2.3741") ** 2 / Q("0.7409")
    )
    check(curvature < 11)

    # sinh(2*(Kc +/- step)) = cosh(2*step) +/- sqrt(2)*sinh(2*step).
    c, s, _ = hyperbolic(2 * step)
    root_lo, root_hi = Q("1.41421356"), Q("1.41421357")
    check(root_lo**2 < 2 < root_hi**2)
    d = Q("0.000127")
    for low, high in (
        (c[0] + root_lo * s[0], c[1] + root_hi * s[1]),
        (c[0] - root_hi * s[1], c[1] - root_lo * s[0]),
    ):
        check(0 < low <= high and (low > 1 or high < 1))
        check(min((low - 1) ** 2, (high - 1) ** 2) > d * high)
    check((1 - s[1] ** 2) * exponential(2 * Q("0.00003201"))[0] > 1)

    # Quarter-disk integral. Only the classical bounds 3.14 < pi < 22/7 enter.
    check(Q("3.14") ** 2 / (2 * d) > exponential(Q("10.56"))[1])
    check(1 - d / Q("3.14") ** 2 > Q("0.9999"))
    lower = d * Q(7, 44) * (Q("10.56") + Q("0.9999")) - Q("0.00003201")
    check(lower > Q("0.000201"))
    field = Q("0.000002")
    gap = (lower - curvature * step**2 - 6 * field) / 4
    check(gap > Q("0.00000325"))
    return curvature, lower, gap


if __name__ == "__main__":
    for label, val in zip(
        (
            "curvature upper",
            "Ising difference lower at H=0",
            "max pressure error lower at |H| <= 2e-6",
        ),
        certificate(),
    ):
        print(f"{label}: {val} ({float(val):.12g})")
