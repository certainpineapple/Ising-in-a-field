"""Rational enclosures for the pressure and magnetic response from tilted cylinders.
Y=exp(-4K), X=exp(-2H). Use --radius for an explicit error on the plane,
or --reference for comparison to a separate two-trace interval.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt
from intervals import ln_bounds, I
from cylinder_intervals import cylinder, validate
from helical_grade import leading
from pair_bounds import certificate as pair


def det_estimate(m, Y, X, bits=120):
    if type(m) is not int or m < 2:
        raise ValueError("m>=2")
    validate(Y, X, bits)
    data = {
        (l, s): cylinder(l, s, Y, X, bits)
        for l in range(1, m + 1)
        for s in range(l + 1)
    }
    p0, m0, _ = data[m, 0]
    pol = [None]
    for l in range(1, m + 1):
        line = []
        for s in range(-m, m + 1):
            p, M, _ = data[max(l, abs(s)), min(l, abs(s))]
            if max(l, abs(s)) == m and min(l, abs(s)) == 0:
                line.append((s, I(0), I(0)))
            else:
                line.append((s, (p0 - p) * l, (m0 - M) * l))
        pol.append(line)
    U = [{0: (I(1), I(0))}]
    B = dB = I(0)
    for j in range(1, m + 1):
        for r, (a, b) in U[j - 1].items():
            if abs(r) <= m:
                B = B + a
                dB = dB + b
        out = {}
        for l in range(1, j + 1):
            for s, a, b in pol[l]:
                for t, (u, v) in U[j - l].items():
                    h = s + t
                    if abs(h) > m * (m - j):
                        continue  # not enough remaining degree to return to zero
                    r, w = out.get(h, (I(0), I(0)))
                    out[h] = (r + a * u, w + a * v + b * u)
        U.append(
            {r: ((u / j).round(bits), (v / j).round(bits)) for r, (u, v) in out.items()}
        )
    A, dA = U[m][0]
    J = p0 - A / B
    Mh = m0 - (dA * B - A * dB) / (B * B)
    ground = I(*ln_bounds(1 / (Y * X), bits + 8)) / 2
    return dict(
        J=J + ground,
        Mhat=Mh,
        raw=p0 + ground,
        rawM=m0,
        A=A,
        B=B,
        dB=dB,
        steps=max(a[2] for a in data.values()),
        count=len(data),
    )


def plane_tail(m, Y, X, a, r=None):
    """Rigorous (often conservative) plane bounds using only the helical data.
    Call with a = det_estimate(m,Y,X). The proved tail uses the first nonzero allowed degree.
    """
    if r is None:
        k = 2
        while k**3 < m:
            k += 1
        r = max(1 - F(1, k), (1 + X) / 2)
    if not isinstance(r, F) or not X < r < 1:
        raise ValueError("require X<r<1")
    d = 2 * m - 1
    t = 2 * r**m / (m * (1 - r))
    z = 4 * r / (1 - r) ** 2 + m * (2 * m + 1) * t
    # The exponent is rounded up, using e^z <= 2^(2z) for z>=0.
    power = -((-2 * z) // 1)
    if power > 500000:
        raise ArithmeticError(
            "majorant too large at this radius; choose another radius"
        )
    C = (1 + t) * (1 << power)
    lead = leading(m, Y)
    error = (C + abs(lead) * r**d) * (X / r) ** (d + 1)
    edot = 2 * (d + 1 + X / (r - X)) * error
    E = I(lead * X**d) + I(-error, error)
    Fdot = I(-2 * d * lead * X**d) + I(-edot, edot)
    delta = E / a["B"]
    dot = (Fdot - a["dB"] * delta) / a["B"]
    return a["J"] - delta, a["Mhat"] - dot


def reference(Y, X, width, bits):
    q = F(isqrt(Y.numerator), isqrt(Y.denominator))
    if q * q != Y:
        raise ValueError("--reference requires Y to be a rational square")
    a = pair(width, q, X, bits=bits)
    if a is None:
        raise ArithmeticError("two-trace plane reference inconclusive")
    return I(*a["p"]), I(*a["M"])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("Y", type=F)
    p.add_argument("X", type=F)
    p.add_argument("--reference", type=int)
    p.add_argument(
        "--radius", type=F, help="also enclose the plane by a direct Cauchy bound"
    )
    p.add_argument("--places", type=int, default=24)
    args = p.parse_args()
    if args.places < 1:
        p.error("positive decimal places required")
    bits = 4 * args.places + 40
    a = det_estimate(args.m, args.Y, args.X, bits)
    print("cylinders, max rounds =", a["count"], a["steps"])
    for k in ("J", "Mhat", "B"):
        print(k, a[k].text(args.places))
    if args.radius is not None:
        u, v = plane_tail(args.m, args.Y, args.X, a, args.radius)
        print("direct p", u.text(args.places))
        print("direct M", v.text(args.places))
    if args.reference:
        u, v = reference(args.Y, args.X, args.reference, bits)
        for k, y in [("raw", u), ("J", u), ("rawM", v), ("Mhat", v)]:
            print(k, "minus plane", (a[k] - y).text(args.places))
