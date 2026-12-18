"""Rigorous finite common-length extrapolation for the ferromagnetic square Ising model.
Rational q=exp(-2K), X=exp(-2|H|). Standard library and local projection_bounds.
No eigenvalue routine required.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from projection_bounds import orbits
from intervals import row_transfer, decimal, ln_bounds, upper_root
from pair_bounds import trace_pair


def validate(m, q, X):
    if (
        type(m) is not int
        or m < 3
        or not isinstance(q, F)
        or not isinstance(X, F)
        or not (0 < q < 1 and 0 < X < 1)
    ):
        raise ValueError("require integer m>=3, rational 0<q,X<1")


def rectangle(l, n, q, X, diag=True):
    """Return reduced Z(n,l), M(n,l) with row width l, even when l does not divide n."""
    validate(l, q, X)
    if type(n) is not int or n < 3:
        raise ValueError("integer n>=3 required")
    a, d, den = row_transfer(l, q, X)
    step = d if diag else a
    count = n * (2 if diag else 1)
    # Correct the relative displacement of two identically oriented half-steps.
    shift = (n % l) if diag else 0
    total = mark = 0
    for s, mult in orbits(l):
        dest = (s >> shift) | ((s & ((1 << shift) - 1)) << (l - shift))
        v = [0] * (1 << l)
        v[s] = 1
        for _ in range(count):
            v = step(v)
        term = mult * v[dest]
        total += term
        mark += term * (l - 2 * s.bit_count())
    return F(total, den**count), F(mark, l * total)


def coefficients(d, r):
    """Ascending coefficients of T_d(2x/r-1)."""
    if type(d) is not int or d < 0 or not isinstance(r, F) or not 0 < r < 1:
        raise ValueError("require d>=0, rational 0<r<1")
    prev, cur = [F(0)], [F(1)]
    for k in range(d):
        s = 1 if k == 0 else 2
        nxt = [F(0)] * (k + 2)
        for j, c in enumerate(cur):
            nxt[j] -= s * c
            nxt[j + 1] += 2 * s * c / r
        for j, c in enumerate(prev):
            nxt[j] -= c
        prev, cur = cur, nxt
    return cur


def purity(m, q, X, diag):
    ((t, _), (a, _)) = trace_pair(m, q, X, diag)
    z = 1 - a * a / t**4
    assert 0 < z < 1
    return z


def layout(m, q, X, diag=True, L=None, j=None, bootstrap=True):
    """Pick an admissible L and n=2^j*m using only finite rational inputs."""
    validate(m, q, X)
    if L is not None and (type(L) is not int or not 3 <= L <= m):
        raise ValueError("L must be in 3..m")
    if j is not None and (type(j) is not int or j < 0):
        raise ValueError("j must be nonnegative")
    nu = 2 if diag else 1
    R = X**nu
    x = purity(m, q, X, diag) if bootstrap else None
    good = x is not None and x <= F(1, 8)
    r = min(R, upper_root(2 * x, m, max(36, m.bit_length() + 1))) if good else R
    factor = 1 if j is None else 1 << j
    if j is None:
        while (2 * x if good else R**m) ** factor > (r / 4) ** m:
            factor *= 2
    n = factor * m
    y = (2 * x) ** factor / 2 if good else None
    for k in range(3, m + 1) if L is None else [L]:
        v = 2 * n * R**k / (1 + R**k)
        seed = (x if k == m else purity(k, q, X, diag)) if bootstrap else None
        if seed is not None and seed <= F(1, 8):
            v = min(v, n * seed / (2 * k * (1 - 4 * seed)))
        if v <= F(1, 4):
            return dict(L=k, m=m, n=n, nu=nu, r=r, u=v / (1 - v), y=y, x=x)
    raise ValueError("No certified start at this width. Increase m or try a smaller j.")


def tail(plan, X, bits):
    nu, n, y = plan["nu"], plan["n"], plan["y"]
    z = X ** (nu * n)
    ep = 2 * z / (nu * n * (1 + z))
    em = 4 * z / (1 + z) ** 2
    if y is not None:
        inv = (1 - 2 * y) / (1 - 4 * y)
        ep = min(ep, ln_bounds(inv, bits)[1] / (4 * nu * n * n))
        em = min(em, inv - 1)
    return ep, em


def adjacent_plan(m, q, X, diag=True, L=None, j=None):
    """Use consecutive rectangles alone to bound h and the spectral edge."""
    validate(m, q, X)
    if m < 4 or (L is not None and (type(L) is not int or not 3 <= L < m)):
        raise ValueError("adjacent rectangles require m>=4 and 3<=L<m")
    if j is not None and (type(j) is not int or j < 0):
        raise ValueError("j must be nonnegative")
    nu = 2 if diag else 1
    R = X**nu
    n = m if j is None else m * (1 << j)
    while True:
        data = {}

        def Z(l):
            if l not in data:
                data[l] = rectangle(l, n, q, X, diag)
            return data[l][0]

        def cap(l, r):
            a = Z(l) ** (l + 1) / Z(l + 1) ** l - 1
            assert a >= 0
            return a / (1 + l * (1 - r))

        y = cap(m - 1, R)
        r = R
        if 0 < y < 1:
            r = min(r, upper_root(y, m - 1, max(36, m.bit_length() + 1)))
        if j is not None or R**n <= (r / 4) ** m:
            break
        n *= 2
    for k in range(3, m) if L is None else [L]:
        u = cap(k, r)
        v = 2 * n * R**k / (1 + R**k)
        if v <= F(1, 4):
            u = min(u, v / (1 - v))
        if u <= F(1, 3):
            return dict(L=k, m=m, n=n, nu=nu, r=r, u=u, y=None, x=None), data
    raise ValueError("No certified start at this width. Increase m or try a smaller j.")


def weighted(cs, L, n, q, X, diag, b, data=None):
    """Finite common length estimator with weights summing to one."""
    assert sum(cs) == 1
    nu = 2 if diag else 1
    a, h = ln_bounds(1 / (q * q * X), b)
    lo, hi = a / 2, h / 2
    ma = F(0)
    for k, c in enumerate(cs, L):
        Z, M = (
            data[k] if data is not None and k in data else rectangle(k, n, q, X, diag)
        )
        a, h = ln_bounds(Z, b)
        s = c / (nu * k * n)
        lo += min(a * s, h * s)
        hi += max(a * s, h * s)
        ma += c * M
    return lo, hi, ma


def certificate(
    m,
    q,
    X,
    diag=True,
    L=None,
    j=None,
    bootstrap=True,
    bits=120,
    negative=False,
    adjacent=False,
):
    if type(bits) is not int or bits < 20:
        raise ValueError("bits must be an integer >=20")
    if adjacent:
        plan, data = adjacent_plan(m, q, X, diag, L, j)
    else:
        plan, data = layout(m, q, X, diag, L, j, bootstrap), None
    L, n, u, nu = plan["L"], plan["n"], plan["u"], plan["nu"]
    cs = coefficients(m - L, plan["r"])
    D = sum(cs)
    assert D >= 1 and 0 <= u <= F(1, 3)
    # Include the loss due to signed coefficients when enclosing logarithms.
    amp = sum(map(abs, cs)) / D
    extra = max(0, amp.numerator.bit_length() - amp.denominator.bit_length() + 2)
    b = bits + extra + 8
    ep, em = tail(plan, X, b)
    fp = ln_bounds(1 / (1 - u), b)[1] / (nu * n * L * D)
    fm = 2 * u / ((1 - u) * D)
    lo, hi, ma = weighted([c / D for c in cs], L, n, q, X, diag, b, data)
    left, right = lo - ep - fp, hi + ep + fp
    low, high = max(F(0), ma - em - fm), min(F(1), ma + em + fm)
    assert left <= right and 0 <= low <= high <= 1
    plan.update(
        p=(left, right),
        M=(-high, -low) if negative else (low, high),
        Jp=(lo, hi),
        JM=-ma if negative else ma,
        ep=ep,
        em=em,
        fp=fp,
        fm=fm,
        amp=amp,
        D=D,
    )
    return plan


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("q", type=F)
    parser.add_argument("X", type=F)
    parser.add_argument("--axis", action="store_true")
    parser.add_argument("--negative", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--bare", action="store_true", help="only use the Lee-Yang bounds"
    )
    mode.add_argument(
        "--adjacent", action="store_true", help="calibrate with consecutive rectangles"
    )
    parser.add_argument("--start", type=int, help="specify L")
    parser.add_argument("--j", type=int, help="use n=m*2^j")
    parser.add_argument("--places", type=int, default=20)
    a = parser.parse_args()
    if a.places < 1:
        parser.error("positive number of places required")
    try:
        out = certificate(
            a.m,
            a.q,
            a.X,
            not a.axis,
            a.start,
            a.j,
            not a.bare,
            bits=4 * a.places + 32,
            negative=a.negative,
            adjacent=a.adjacent,
        )
    except ValueError as e:
        parser.error(str(e))
    print("L,m,n =", out["L"], a.m, out["n"])
    for k in ("r", "u", "amp"):
        print(k, "<=", decimal(out[k], a.places, True))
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
        print("width <=", decimal(hi - lo, a.places, True))
