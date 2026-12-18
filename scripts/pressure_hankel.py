"""Hankel extrapolation from five cylinder averages with interval bounds."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial
from intervals import I, ln_bounds
from strip_arithmetic import Jet, minors, intersect, validate, enclose
from cylinder_intervals import cylinder


def mean_rows(l, Y, X, bits=160):
    validate(Y, X, bits)
    if type(l) != int or l < 1:
        raise ValueError("positive integer length required")
    L = l + 4
    c = 3 * L + 1
    q = c * L
    out = []
    for j in range(l, L + 1):
        W = Jet(I(0), I(0))
        ep = em = F(0)
        for h in range(-L, 2 * L + 1):
            t, s = sorted((abs(j - h), abs(h)), reverse=True)
            p, m, _ = cylinder(t, s, Y, X, bits)
            mult = j + (q - c * j if h == -L else 0)
            W = W + Jet(p, m - 1) * mult
            tail = mult * X ** (t + s) / (1 - X)
            ep += 2 * tail / (t + s)
            em += 4 * tail
        out.append((W / q, ep / q, em / q))
    return out


def maxabs(x):
    return max(abs(x.l), abs(x.h))


def minabs(x):
    if x.l <= 0 <= x.h:
        return F(0)
    return min(abs(x.l), abs(x.h))


def determinant_bound(l, b, X):
    # Total order b*l+b*(b-1) plus the cost of b-1 residual factors.
    if b not in (2, 3):
        raise ValueError("order 2 or 3 required")
    extra = (b - 1) * l + (b - 1) * (b - 2)
    d = b * l + b * (b - 1) + extra
    r = max(F(extra, extra + b), (1 + X) / 2)
    val = factorial(b) * (F(2, l) / (1 - r)) ** b * X**d / r**extra
    # Cauchy bound on the residual disk after removing the zero at the origin.
    return val, 2 * val * (d + X / (r - X))


def enclosures(l, Y, X, bits=160, negative=False):
    rows = mean_rows(l, Y, X, bits)
    v = [w for w, _, _ in rows]
    lo, hi = ln_bounds(1 / (Y * X), bits + 4)
    ground = I(lo / 2, hi / 2).round(bits)
    result = {}
    sign = -1 if negative else 1

    def put(k, t, ep, em):
        nonlocal result
        p = (t.p + ground).round(bits)
        m = ((t.h + 1) * sign).round(bits)
        result[k] = {"p": p, "M": m, "ep": ep, "em": em}
        return p + I(-ep, ep), m + I(-em, em)

    p, m = put("mean", *rows[0])
    for w, ep, em in rows[1:]:
        p = intersect(p, w.p + ground + I(-ep, ep))
        m = intersect(m, ((w.h + 1) * sign) + I(-em, em))
    put("last", *rows[-1])
    for key, k, j, (D, S) in [
        ("early2", 2, 0, minors(v)[0]),
        ("late2", 2, 2, minors(v[2:] + v[:2])[0]),
        ("both", 3, 0, minors(v)[1]),
    ]:
        gap = minabs(S.p)
        if not gap:
            result[key] = None
            continue
        B, T = determinant_bound(l + j, k, X)
        ep = B / gap
        em = (T + ep * maxabs(S.h)) / gap
        pp, mm = put(key, v[j] + D / S, ep, em)
        p = intersect(p, pp)
        m = intersect(m, mm)
    result["cert"] = {"p": p, "M": intersect(m, I(-1, 0) if negative else I(0, 1))}
    return result


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("length", type=int)
    ap.add_argument("Y", type=F)
    ap.add_argument("X", type=F)
    ap.add_argument("--bits", type=int, default=160)
    ap.add_argument("--places", type=int, default=24)
    ap.add_argument("--negative", action="store_true")
    ap.add_argument("--compare", help="optional independent pressure JSON")
    a = ap.parse_args()
    res = enclosures(a.length, a.Y, a.X, a.bits, a.negative)
    ref = (
        enclose(a.Y, a.X, negative=a.negative, bits=a.bits, table=a.compare)
        if a.compare
        else None
    )
    for k, v in res.items():
        if v is None:
            print(k, "denominator interval contains zero")
            continue
        for label in ("p", "M"):
            print(k, label, v[label].text(a.places))
            if ref:
                ii = I(*ref[label])
                if k == "cert":
                    intersect(ii, v[label])
                else:
                    print("  estimate minus plane", (v[label] - ii).text(a.places))
