"""Finite-doubling bounds for the isotropic ferromagnetic square Ising model.
Only Python >=3.10 and the local intervals, projection_bounds and five_tori modules are needed.
All interval endpoints are fractions. The field is positive unless --negative.
"""

from fractions import Fraction as F
import argparse
from intervals import decimal, ln_bounds
from projection_bounds import partition_data
from five_tori import traces, evaluate


def square_bound(x):
    """Upper bound on Q(2n,h)-1 from Q(n,h)-1 <= x."""
    if x < 0 or x * x >= 2:
        raise ValueError("ratio outside moment inequality")
    return x * x / (2 - x * x)


def double_step(u, z=F(1)):
    """Bound the two successive ratio excesses at doubled size.
    z=Q(2m,m) if already available, else its lower bound 1.
    """
    if z < 1:
        raise ValueError("bad lower bound")
    v = square_bound(u)
    g = (1 + u) ** 2 * (1 + v) / z**2 - 1
    if g < 0:
        raise ValueError("inconsistent input")
    return v, square_bound(g)


def up(v, bits):
    k = 1 << bits
    return F(-((-v * k) // 1), k)


def tail(u, z=F(1), bits=100, rounds=5):
    """Upper bounds on 4m^2*(t_2m-p) and sum of future ratio excesses.
    None means this sufficient test was inconclusive.
    """
    if u < 0 or z < 1 or rounds < 1 or bits < 8:
        raise ValueError("invalid seed or precision")
    x = u
    cost = F(0)
    total = F(0)
    for i in range(rounds):
        try:
            v, y = double_step(x, z if i == 0 else F(1))
        except ValueError:
            return None
        v, y = up(v, bits), up(y, bits)
        cost += (2 * v + y) / 4 ** (i + 1)
        total += v + y
        x = y
        if x == 0 or x < F(1, 1 << (bits // 2)):
            break
    if x > F(1, 4):
        return None
    # T(x) <= (15/4)x^2 for 0<=x<=1/4.
    s = F(15, 4) * x
    return cost + 2 * x * x / 4 ** (i + 1), total + 5 * x * x / (1 - s * s)


def exp_bound(s):
    """Rational upper bound on exp(s) for small positive s."""
    if not 0 <= s < 16:
        raise ValueError("bound not useful")
    return (1 - s / 16) ** (-16)


def data3(m, q, X):
    return dict(zip(("R1", "R2", "D2"), partition_data(m, q, X)))


def seeds(data):
    """Absolute lower bound F0 on reduced Z_2m, and two ratio excesses."""
    t, r, g = (data[k][0] for k in ("R1", "R2", "D2"))
    F0 = (2 * r * r + g * g - t**4) / 2
    if F0 <= 0:
        return None
    u = r * r / F0 - 1
    w = g * g / F0 - 1
    assert u >= 0 and w >= 0
    return F0, u, w


def certificate(m, q, X, data=None, bits=100):
    """Primary certificate; data=None uses only R1,R2,D2."""
    if data is None:
        data = data3(m, q, X)
    s = seeds(data)
    if s is None:
        return None
    F0, u, w = s
    t, r, g = (data[k][0] for k in ("R1", "R2", "D2"))
    mt, mr, mg = (data[k][1] for k in ("R1", "R2", "D2"))
    z = r * r / data["R4"][0] if "R4" in data else F(1)
    future = tail(u, z, bits)
    if future is None:
        return None
    cost, total = future
    N = m * m
    p0L, p0H = ln_bounds(1 / (q * q * X), bits)
    lo = p0L / 2 + (ln_bounds(F0, bits)[0] - cost) / (4 * N)
    hi = p0H / 2 + min(
        ln_bounds(v, bits)[1] / (N * int(k[1])) for k, (v, _) in data.items()
    )
    # The derivative of the unnormalized four-sheet difference is nonnegative.
    L = (2 * r * r * mr + g * g * mg - t**4 * mt) / 2
    mmlo = max(max(mu for _, mu in data.values()), L / (g * g))
    mmhi = (
        min(F(1), min((1 + w) * mg, (1 + u) * mr) * exp_bound(total))
        if total < 16
        else F(1)
    )
    assert lo <= hi and mmlo <= mmhi
    return dict(
        p=(lo, hi),
        M=(mmlo, mmhi),
        seed=u,
        diagonal=w,
        tail_pressure=cost,
        tail_magnetization=total,
    )


def combined(m, q, X, negative=False, bits=100):
    data = traces(m, q, X)
    ans = evaluate(m, q, X, data, bits)
    cert = certificate(m, q, X, data, bits)
    out = {}
    for k in ("p", "M"):
        lo, hi = ans[k]
        if cert:
            a, b = cert[k]
            lo, hi = max(lo, a), min(hi, b)
        assert lo <= hi
        out[k] = (-hi, -lo) if negative and k == "M" else (lo, hi)
    out["certified_doubling"] = cert is not None
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("q", type=F)
    p.add_argument("X", type=F)
    p.add_argument("--negative", action="store_true")
    p.add_argument("--places", type=int, default=18)
    p.add_argument(
        "--three", action="store_true", help="use only the three-trace certificate"
    )
    a = p.parse_args()
    if a.m < 3 or a.places < 1 or not 0 < a.q < 1 or not 0 < a.X < 1:
        p.error("expect width>=3, positive precision, 0<q,X<1")
    bits = 4 * a.places + 32
    if a.three:
        ans = certificate(a.m, a.q, a.X, bits=bits)
        if ans is None:
            print("Three-trace certificate inconclusive at this width.")
            raise SystemExit(0)
        if a.negative:
            lo, hi = ans["M"]
            ans["M"] = -hi, -lo
    else:
        ans = combined(a.m, a.q, a.X, a.negative, bits)
        print(
            "doubling test passed"
            if ans["certified_doubling"]
            else "using field bounds only"
        )
    for k in ("p", "M"):
        l, h = ans[k]
        print(
            k,
            "in",
            "[" + decimal(l, a.places, False) + ", " + decimal(h, a.places, True) + "]",
        )
