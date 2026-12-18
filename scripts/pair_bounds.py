"""Isotropic square-lattice Ising using just two traces and a scalar recurrence.
Inputs q=exp(-2K), X=exp(-2|H|); X=1 is supported for the high-temperature test.
Uses only the standard library and local intervals and projection_bounds modules.
"""

from fractions import Fraction as F
from argparse import ArgumentParser
from intervals import decimal, ln_bounds, row_transfer
from projection_bounds import orbits


def trace_pair(m, q, X, diag=True):
    if (
        not isinstance(m, int)
        or m < 3
        or not isinstance(q, F)
        or not isinstance(X, F)
        or not 0 < q < 1
        or not 0 < X <= 1
    ):
        raise ValueError("require integer m>=3, rational 0<q<1 and 0<X<=1")
    a, d, den = row_transfer(m, q, X)
    step = d if diag else a
    turns = m * (2 if diag else 1)
    total = [0, 0]
    mark = [0, 0]
    for state, mult in orbits(m):
        v = [0] * (1 << m)
        v[state] = 1
        for j in range(2):
            for _ in range(turns):
                v = step(v)
            term = mult * v[state]
            total[j] += term
            mark[j] += term * (m - 2 * state.bit_count())
    return tuple(
        (F(z, den ** (turns * (j + 1))), F(mark[j], m * z)) for j, z in enumerate(total)
    )


def four_lower(x):
    return 1 - 2 * x + x * x / 2


def seed_excess(x):
    return (1 - x) / four_lower(x) - 1


def advance(x):
    if not 0 <= x <= F(3, 10):
        raise ValueError("the one-ratio test is inconclusive")
    s = seed_excess(x) ** 2
    return s * (1 - s / 4)


def admissible(x):
    return 0 < x <= F(3, 10) and advance(x) < x


def majorant(x):
    """Both quadratic contraction and the infinite-product bound at scale x."""
    h = four_lower(x)
    y = advance(x)
    return max(y / (x * x), (1 - h) / (x - h * y))


def up_significant(y, bits):
    k = 1 << (bits + max(0, y.denominator.bit_length() - y.numerator.bit_length()))
    return F(-((-y * k) // 1), k)


def deletion_cap(m, N, q, X, mr, x, bits=110):
    """Additional upper bound for the magnetization of the 2m square."""
    simple = mr * (1 - x) / four_lower(x)
    if X == 1:
        return simple
    H = ln_bounds(1 / X, bits)[0] / 2
    K = ln_bounds(1 / q, bits)[1] / 2
    c = ln_bounds((1 + X) ** 2 / (4 * X), bits)[0] / 2
    if min(c, H) <= 0:
        return simple
    r = seed_excess(x)
    B = (1 + 4 * K / H) * r * ln_bounds((1 << (2 * m)) / r, bits)[1] / (4 * N * (1 + r))
    cap = min(simple, mr + 2 * B / H)
    if B < c:
        cap = min(cap, mr / (1 - B / c))
    return cap


def evaluate_pair(m, q, X, data, diag=True, bits=110, rounds=5):
    """Pass the square and double-rectangle data from trace_pair."""
    if rounds < 1 or bits < 20:
        raise ValueError("use at least one step and 20 bits")
    (T, mt), (R, mr) = data
    P = R / T**2
    x = 1 - P * P
    assert 0 < x < 1
    if not admissible(x):
        return None
    N = m * m * (2 if diag else 1)
    p0lo, p0hi = ln_bounds(1 / (q * q * X), bits)
    # At scale i, 4N*(t_i - t_(i+1)) <= -4^(-i)*log(four_lower(x_i)).
    loss = F(0)
    mfactor = 1 - x
    rlower = F(0)
    y = x
    for i in range(rounds):
        loss -= ln_bounds(four_lower(y), bits)[0] / 4**i
        mfactor /= four_lower(y)
        rlower = max(rlower, -ln_bounds(advance(y) / y, bits)[1] / (m * 2**i))
        y = min(y, up_significant(advance(y), bits))
        assert admissible(y)
    remain = 1 - majorant(y) * y
    loss -= ln_bounds(remain, bits)[0] / 4**rounds
    mfactor /= remain
    rlower = max(rlower, -ln_bounds(advance(y) / y, bits)[1] / (m * 2**rounds))
    lo = p0lo / 2 + (4 * ln_bounds(T, bits)[0] - loss) / (4 * N)
    hi = p0hi / 2 + ln_bounds(R, bits)[1] / (2 * N)
    cap = deletion_cap(m, N, q, X, mr, x, bits)
    mhi = min(F(1), cap * mfactor * four_lower(x) / (1 - x))
    assert lo <= hi and 0 <= mt <= mr <= mhi <= mr * mfactor
    return dict(
        p=(lo, hi), M=(mr, mhi), x=x, cover_cap=cap, factor=mfactor, length_lower=rlower
    )


def certificate(m, q, X, diag=True, bits=110, rounds=5, negative=False):
    raw = trace_pair(m, q, X, diag)
    out = evaluate_pair(m, q, X, raw, diag, bits, rounds)
    if negative and out:
        l, h = out["M"]
        out["M"] = -h, -l
    return out


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("m", type=int)
    p.add_argument("q", type=F)
    p.add_argument("X", type=F)
    p.add_argument(
        "--axis", action="store_true", help="ordinary tori in place of diagonal ones"
    )
    p.add_argument("--negative", action="store_true")
    p.add_argument("--places", type=int, default=18)
    a = p.parse_args()
    if a.places < 1:
        p.error("positive precision required")
    out = certificate(a.m, a.q, a.X, not a.axis, 4 * a.places + 40, negative=a.negative)
    if out is None:
        print("Two-trace test inconclusive at this width.")
    else:
        print("x <=", decimal(out["x"], a.places, True))
        for k in ("p", "M"):
            lo, hi = out[k]
            print(
                k,
                "in",
                "["
                + decimal(lo, a.places, False)
                + ", "
                + decimal(hi, a.places, True)
                + "]",
            )
        if a.X < 1:
            print(
                "axis" if a.axis else "diagonal",
                "inverse correlation length >=",
                decimal(out["length_lower"], a.places, False),
            )
        else:
            print("Zero-field high-temperature criterion passed.")
