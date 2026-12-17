"""Chebyshev bounds for exact boundary moments and the renewal root.
All core tests use Fractions, including matrix definiteness and error bounds.
"""

from fractions import Fraction as F
from corner_root import exp_minus_lower
from intervals import ln_bounds, decimal


def cheb(n, x):
    x = F(x)
    if n < 0:
        raise ValueError()
    a, b = F(1), x
    for _ in range(n):
        a, b = b, 2 * x * b - a
    return a


def weight(k, z):
    """Coefficients of (1+T_k(2t/z-1))/2."""
    z = F(z)
    if k < 0 or z <= 0:
        raise ValueError()
    a, b = [F(1)], [F(-1), F(2) / z]
    for _ in range(k):
        c = [F(0)] * (len(b) + 1)
        for i, w in enumerate(b):
            c[i] -= 2 * w
            c[i + 1] += 4 * w / z
        for i, w in enumerate(a):
            c[i] -= w
        a, b = b, c
    a[0] += 1
    return [c / 2 for c in a]


def tilt(u, k, z):
    u = list(map(F, u))
    c = weight(k, z)
    if k >= len(u):
        raise ValueError("too few moments")
    v = [sum(a * b for a, b in zip(c, u[i:])) for i in range(len(u) - k)]
    if v[0] <= 0:
        raise ValueError("empty tilt")
    return [a / v[0] for a in v]


def alpha_lower(q, X):
    q, X = F(q), F(X)
    if not 0 < q < 1 or not 0 < X < 1:
        raise ValueError("physical q and X required")
    z = 2 * q * X**2 + 2 * q * q * X**5 / (1 - X)
    a = exp_minus_lower(z, 90 + 2 * int(z))
    if a <= 0:
        raise ArithmeticError("alpha precision")
    return a


def degrees(q, X):
    q, X = F(q), F(X)
    mass = alpha_lower(q, X)
    Y = q * q
    eps = 4 * (1 - Y) * X**2 * q**6 / (1 + X**2 * q**6 + 2 * X * q**4) ** 2
    bound = 8 / (eps**4 * (1 - X) * mass)
    j, v = 0, F(1)
    while v < bound:
        j += 1
        v /= X
    k = 0
    a, b = F(1), 1 / X
    while (1 + a) / 2 < bound:
        k += 1
        a, b = b, 2 * b / X - a
    return j, k


def positive_definite(G):
    # Exact Schur complements. A singular difference is not positive definite.
    while G:
        h = G[0][0]
        if h <= 0:
            return False
        G = [
            [x - u * v / h for x, v in zip(row[1:], G[0][1:])]
            for row, u in [(r, r[0]) for r in G[1:]]
        ]
    return True


def enclose_b(u, Z, a, bits=80):
    """Return bounds for the leading support b, given moments 0..N,
    atom >=a, remaining relative support <=Z. Includes bisection error.
    """
    u = list(map(F, u))
    Z, a = F(Z), F(a)
    n = len(u) - 1
    if bits < 1 or n < 1 or u[0] != 1 or u[1] <= 0 or not 0 < a <= 1 or not 0 < Z < 1:
        raise ValueError("moments or parameters")
    start = (n - 1) % 2
    d = (n - 1) // 2
    if not positive_definite(
        [[u[i + j + start] for j in range(d + 1)] for i in range(d + 1)]
    ):
        raise ValueError("pencil must be regular")
    l, h = F(0), u[1] / a
    for _ in range(bits):
        v = (l + h) / 2
        G = [
            [v * u[i + j + start] - u[i + j + start + 1] for j in range(d + 1)]
            for i in range(d + 1)
        ]
        if positive_definite(G):
            h = v
        else:
            l = v
    fac = 1 + 2 * (1 - a) / (a * (1 + cheb(n - 1, 2 / Z - 1)))
    return l, min(u[1] / a, h * fac)


def pressure_error(n, Z, a, bits=80):
    Z, a = F(Z), F(a)
    if n < 1 or not 0 < a <= 1 or not 0 < Z < 1 or bits < 1:
        raise ValueError("degree or parameters")
    return ln_bounds(1 + 2 * (1 - a) / (a * (1 + cheb(n - 1, 2 / Z - 1))), bits)[1]


def report():
    rows = []
    for X in [F(1, 2), F(9, 10), F(99, 100)]:
        q = F(1, 2)
        a = alpha_lower(q, X)
        j, k = degrees(q, X)
        rows.append(
            {
                "X": str(X),
                "sufficient_shift": j,
                "filter_degree": k,
                "log_error_if_23_exact_moments": decimal(
                    pressure_error(23, X, a, 180), 26, True
                ),
            }
        )
    b, Z, a = F(8, 9), F(1, 2), F(3, 4)
    u = [b**j * (a + (1 - a) * Z**j / (j + 1)) for j in range(18)]
    examples = []
    for n in [5, 6, 9, 10, 13, 14, 16, 17]:
        l, h = enclose_b(u[: n + 1], Z, a)
        if not 0 < l <= b <= h:
            raise ArithmeticError("synthetic measure outside interval")
        examples.append(
            {
                "N": n,
                "b": [decimal(l, 22, False), decimal(h, 22, True)],
                "plain_ratio_rel_error": decimal(b * u[n - 1] / u[n] - 1, 22, True),
                "pencil_rel_width": decimal((h - l) / l, 22, True),
            }
        )
    return {
        "q": "1/2",
        "conditional_bounds": rows,
        "synthetic_model": {
            "leading": "8/9",
            "mass": "3/4",
            "uniform": ["0", "4/9"],
            "examples": examples,
        },
    }


if __name__ == "__main__":
    import json
    from argparse import ArgumentParser
    from pathlib import Path

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    p = Path(__file__).resolve().parents[1] / "output" / "checks" / "filters.json"
    result = report()
    for d in result["conditional_bounds"]:
        print(d)
    if args.write:
        p.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    elif result != json.loads(p.read_text(encoding="utf8")):
        raise ArithmeticError("report mismatch")
    print("Eight synthetic cases verified. The Ising rows assume exact moments.")
