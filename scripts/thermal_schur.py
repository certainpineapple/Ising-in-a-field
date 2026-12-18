"""Two-point Schur bounds for M and exp(f)/(1-s^2). Exact arithmetic."""

from fractions import Fraction as F
from functools import lru_cache

from two_temperatures import add, scale, mul, inv, powers, data, physical, rough_log


class Unique(Exception):
    """The last bounded Schur function is identically +1 or -1."""

    def __init__(self, sign):
        self.sign = sign


def exp_zero(f):
    """Exponential of a truncated series without constant term."""
    assert not f[0]
    c = [F(1)]
    for j in range(1, len(f)):
        c.append(sum(k * f[k] * c[j - k] for k in range(1, j + 1)) / j)
    return c


def zero_field(Y, terms=4096, bits=80):
    """Bounds for exp(p(K,0)-2K), where Y=exp(-4K).
    Use dyadic upper and lower iterates for the Onsager log series.
    """
    Y = F(Y)
    if not (0 < Y < 1 and terms >= 1 and bits > 0):
        raise ValueError("invalid zero-field parameters")
    v2 = 16 * Y * (1 - Y) ** 2 / (1 + Y) ** 4
    return log_integral_factor(1 + Y, v2, terms, bits)


def log_integral_factor(prefactor, v2, terms, bits):
    """prefactor * exp(-sum_j binom(2j,j)^2*(v2/16)^j/(4j))."""
    if not (0 <= v2 <= 1 and terms >= 1 and bits >= 1):
        raise ValueError("invalid log integral parameters")
    u, v = v2.numerator, v2.denominator
    scale0 = 1 << bits
    la = ha = scale0
    ls = hs = 0
    for k in range(1, terms + 1):
        top, bot = u * (2 * k - 1) ** 2, v * 4 * k * k
        la, ha = la * top // bot, -((-ha * top) // bot)
        ls += la // (4 * k)
        hs -= (-ha) // (4 * k)
        if ha < 2:
            break
    tail = F(1, 12 * k)
    if u < v:
        tail = min(tail, F(ha * u, scale0 * 4 * (k + 1) * (v - u)))
    l, h = F(ls, scale0), F(hs, scale0) + tail
    # Alternating Taylor bounds. Round once before taking powers.
    i, j = F((l * scale0) // 1, scale0), -F((-h * scale0) // 1, scale0)
    assert 0 <= i <= j < 1
    a = b = ta = tb = F(1)
    for k in range(1, 2 * (bits // 6 + 2)):
        ta, tb = -ta * j / k, -tb * i / k
        a += ta
        if k < 2 * (bits // 6 + 2) - 1:
            b += tb
    return F((prefactor * a * scale0) // 1, scale0), -F(
        (-prefactor * b * scale0) // 1, scale0
    )


@lru_cache(None)
def poles(b, terms, bits):
    if not terms:
        return F(0), F(0)
    return tuple(
        zero_field(F(1, 2) + s * b / (1 + b * b), terms, bits)[0] / 4 for s in (1, -1)
    )


def subtract(jet, a, weights):
    out = jet.copy()
    for sign, c in zip((1, -1), weights):
        out[0] -= c * (1 + sign * a) / (1 - sign * a)
        for j in range(1, len(jet)):
            out[j] -= 2 * c * sign**j / (1 - sign * a) ** (j + 1)
    return out


def local_jets(b, n, hot, *, supplied=None):
    """Taylor jets in s-a at a=+b (hot) or a=-b (cold).
    M=physical magnetization, R=exp(f)/(1-s^2) along the disk.
    """
    g, _, h = data(n) if supplied is None else supplied
    a = b if hot else -b
    one = [F(1)] + [F(0)] * n
    s = [a, F(1)] + [F(0)] * (n - 1)
    X = mul(s, s)
    Y = scale(
        mul(add(s, scale(one, b)), mul(add(one, scale(s, b)), inv(s))),
        1 / (2 * (1 + b * b)),
    )
    if hot:
        Y = add(Y, scale(one, -1))
    assert Y[0] == 0
    yp = powers(Y, n)
    if hot:
        d = inv(add(one, X))
        S = mul(X, mul(d, d))
        sp = powers(S, n)
        base = mul(add(one, scale(X, -1)), d)
        M = base.copy()
        J = [F(0)] * (n + 1)
        for (k, j), c in h.items():
            if c:
                v = scale(mul(sp[j], yp[k]), c)
                J = add(J, v)
                M = add(M, scale(mul(base, v), -2 * j))
    else:
        xp = powers(X, max((j for j, k in g), default=0))
        base = M = one.copy()
        J = [F(0)] * (n + 1)
        for (j, k), c in g.items():
            v = scale(mul(xp[j], yp[k]), c)
            J = add(J, v)
            M = add(M, scale(v, -2 * j))
    R = mul(exp_zero(J), inv(add(one, scale(X, -1))))
    if hot:
        R = mul(R, add(one, X))
    return a, M, R


def deflate(self_jet, node, center, c):
    """Cayley transform about c, then divide out a zero at center."""
    top = list(self_jet)
    bottom = top.copy()
    top[0] -= c
    bottom[0] += c
    if node == center:
        assert top[0] == 0
        top, bottom = top[1:], bottom[:-1]
    if not top:
        return []
    length = len(top)
    zero = F(0)
    p = [
        (1 - node * center) * top[i] - center * (top[i - 1] if i else zero)
        for i in range(length)
    ]
    if node != center:
        bottom = [
            (node - center) * bottom[i] + (bottom[i - 1] if i else zero)
            for i in range(length)
        ]
    if bottom[0] == p[0]:
        raise Unique(1)
    if bottom[0] == -p[0]:
        raise Unique(-1)
    return mul(add(bottom, p), inv(add(bottom, scale(p, -1))))


def reduce_jets(nodes):
    """Map finite Taylor data for a positive-real function to Schur parameters."""
    nodes = [(a, list(t)) for a, t in nodes if t]
    out = []
    while nodes:
        a, jet = nodes.pop(0)
        c = jet[0]
        if c <= 0:
            raise ArithmeticError("singular Schur data")
        out.append((a, c))
        if not nodes and len(jet) == 1:
            break
        try:
            nodes = [(x, deflate(t, x, a, c)) for x, t in nodes]
            if len(jet) > 1:
                nodes.append((a, deflate(jet, a, a, c)))
        except Unique as fixed:
            out.append((None, fixed.sign))
            return out
    return out


def interval(params, w):
    """w is real, larger than all nodes. Start at 0 and +infinity."""
    lo, hi = (F(0), F(1)), (F(1), F(0))
    for a, c in reversed(params):
        if a is None:
            lo = hi = hi if c > 0 else lo
            continue
        x, y = (1 + w) * (1 - a), (1 - w) * (1 + a)

        def update(pair):
            p, q = pair
            return (c * (x * p + y * q), y * p + x * q)

        lo, hi = update(lo), update(hi)
    return lo[0] / lo[1], hi[0] / hi[1]


def input_jets(b, n, weights=(F(0), F(0))):
    b = F(b)
    if not (abs(b) < 1 and n >= 1):
        raise ValueError("require |b|<1 and positive order")
    if not b:
        _, field, _ = data(n)
        v = [F(1)]
        logp = [F(0)]
        for j in range(1, n + 1):
            f = sum(t / 2**i for i, t in enumerate(field[j]))
            v.extend([F(0), -2 * j * f])
            logp.extend([F(0), f + F(1, j)])
        v.append(F(0))
        logp.append(F(0))
        R = subtract(exp_zero(logp), F(0), weights)
        return [(F(0), v)], [(F(0), R)]
    a, ma, ra = local_jets(b, n, False)
    d, md, rd = local_jets(b, n, True)
    return [(a, ma), (d, md)], [
        (a, subtract(ra, a, weights)),
        (d, subtract(rd, d, weights)),
    ]


def schur_data(b, n, weights=(F(0), F(0))):
    return tuple(reduce_jets(jets) for jets in input_jets(b, n, weights))


def bound(b, w, n, terms=0, pole_bits=60, fixed=0):
    b, w = F(b), F(w)
    physical(b, w)
    weights = poles(b, terms, pole_bits)
    known = -subtract([F(0)], w, weights)[0]
    if fixed:
        from schur_fixed import fixed_interval

        m, r = (fixed_interval(jets, w, fixed) for jets in input_jets(b, n, weights))
    else:
        m, r = (interval(t, w) for t in schur_data(b, n, weights))
    return m, tuple(x + known for x in r)


def physical_box(b, w, n, bits=120, terms=0, pole_bits=60, fixed=0):
    b, w = F(b), F(w)
    y, t = physical(b, w)
    (m1, m2), (r1, r2) = bound(b, w, n, terms, pole_bits, fixed)

    def log_pressure(r):
        # Round outwards before the logarithm to keep its denominator small.
        a = (1 - w * w) ** 2 * r * r / (w * w * y)
        scale = 1 << bits
        l = F((a * scale) // 1, scale)
        h = l + F(1, scale)
        if l <= 0:
            l = a
        return rough_log(l, bits)[0] / 2, rough_log(h, bits)[1] / 2

    return (log_pressure(r1)[0], log_pressure(r2)[1]), (m1, min(F(1), m2))


if __name__ == "__main__":
    from strip_bounds import decimal_end

    for b, w in (
        (F(-7, 11), F(11, 17)),
        (F(-1, 3), F(3, 5)),
        (F(3, 28), F(8, 27)),
        (F(0), F(1, 2)),
    ):
        for key, (lo, hi) in zip(("p", "M"), physical_box(b, w, 10)):
            print(b, w, key, decimal_end(lo, False, 26), decimal_end(hi, True, 26))
