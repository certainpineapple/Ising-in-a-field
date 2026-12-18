"""Independent finite-square checks of the four-spin and cavity formulas.

Row elimination computes every coefficient of q^B z^V, B = broken bonds,
V = negative spins. No cluster or Pfaffian identity is used for the sums.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb


def geometry(side, kind):
    mid = side // 2
    sites = {(i, j) for i in range(side) for j in range(side)}
    if kind == "square":
        if side % 2 or side < 2:
            raise ValueError("central face requires even side")
        offsets = [(-1, -1), (0, -1), (0, 0), (-1, 0)]
    elif kind in ("hole", "full"):
        if not side % 2 or side < 3:
            raise ValueError("central star requires odd side")
        if kind == "hole":
            sites.remove((mid, mid))
        offsets = [(0, 1), (1, 0), (0, -1), (-1, 0)]
    else:
        raise ValueError(kind)
    return sites, [(mid + i, mid + j) for i, j in offsets]


@lru_cache(maxsize=32)
def coefficients(side, kind, marked):
    """Rows indexed by V, then B, each coefficient a signed count."""
    sites, corners = geometry(side, kind)
    marks = {(side // 2, side // 2) if i == 4 else corners[i] for i in marked}
    assert marks <= sites
    n = len(sites)
    e = sum((i - 1, j) in sites for i, j in sites) + sum(
        (i, j - 1) in sites for i, j in sites
    )
    # One signed coefficient has magnitude <= 2^n. Q and Z are shifts.
    bits = n + 3
    zshift = (e + 1) * bits
    row = [1] + [0] * ((1 << side) - 1)
    for j in range(side):
        for i in range(side):
            bit = 1 << i
            up, left = (i, j - 1) in sites, (i - 1, j) in sites
            for start in range(0, len(row), 2 * bit):
                for k in range(start, start + bit):
                    u, v = row[k], row[k + bit]
                    if (i, j) not in sites:
                        row[k], row[k + bit] = u + v, 0
                        continue
                    if up:
                        a, b = u + (v << bits), (u << bits) + v
                    else:
                        a = b = u + v
                    if left:
                        if k & (bit >> 1):
                            a <<= bits
                        else:
                            b <<= bits
                    row[k] = a
                    row[k + bit] = (-b if (i, j) in marks else b) << zshift
    packed = sum(row)
    base = 1 << bits
    out = []
    for _ in range(n + 1):
        coeff = []
        for _ in range(e + 1):
            digit = ((packed + base // 2) & (base - 1)) - base // 2
            packed = (packed - digit) >> bits
            coeff.append(digit)
        out.append(tuple(coeff))
    assert packed == 0 and out[0][0] == 1
    assert sum(sum(r) for r in out) == (0 if marked else 1 << n)
    return tuple(out)


class Jet:
    """Rational jets through order 11 in w=1-q or z."""

    n = 12

    def __init__(self, c):
        self.a = tuple(map(Q, c)) + (Q(0),) * (self.n - len(c))
        assert len(self.a) == self.n

    @staticmethod
    def lift(c):
        return c if isinstance(c, Jet) else Jet([c])

    def __add__(self, other):
        return Jet([a + b for a, b in zip(self.a, self.lift(other).a)])

    __radd__ = __add__

    def __neg__(self):
        return Jet([-a for a in self.a])

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        v = self.lift(other).a
        return Jet(
            [sum(self.a[i] * v[j - i] for i in range(j + 1)) for j in range(self.n)]
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = self.lift(other).a
        out = []
        for j in range(self.n):
            out.append((self.a[j] - sum(v[j - i] * out[i] for i in range(j))) / v[0])
        return Jet(out)

    def __pow__(self, power):
        y = Jet([1])
        for _ in range(power):
            y = y * self
        return y

    def leading(self):
        return next(((j, a) for j, a in enumerate(self.a) if a), None)


def series(side, kind, marked, variable, fixed):
    mat = coefficients(side, kind, marked)
    p, r = fixed.numerator, fixed.denominator
    if variable == "w":
        # Evaluate z first. Divide only after the integer sum.
        n = len(mat) - 1
        scales = [p**i * r ** (n - i) for i in range(n + 1)]
        poly = [sum(s * x for s, x in zip(scales, col)) for col in zip(*mat)]
        return Jet(
            [
                Q((-1) ** j * sum(comb(i, j) * v for i, v in enumerate(poly)), r**n)
                for j in range(Jet.n)
            ]
        )
    if variable != "z":
        raise ValueError(variable)
    e = len(mat[0]) - 1
    scales = [p**i * r ** (e - i) for i in range(e + 1)]
    return Jet(
        [Q(sum(s * x for s, x in zip(scales, row)), r**e) for row in mat[: Jet.n]]
    )


def direct_test(side, kind, variable, fixed):
    norm = series(side, kind, (), variable, fixed)

    def moment(*mark):
        return series(side, kind, mark, variable, fixed) / norm

    x, y, f = moment(0, 1), moment(0, 2), moment(0, 1, 2, 3)
    pf = 2 * x * x - y * y
    result = {"defect": f - pf}
    if kind == "hole":
        q = Jet([1, -1]) if variable == "w" else Jet([fixed])
        z = Jet([0, 1]) if variable == "z" else Jet([fixed])
        t, u = (1 - q) / (1 + q), (1 - z) / (1 + z)
        full = series(side, "full", (), variable, fixed)
        m = series(side, "full", (4,), variable, fixed) / full
        c = series(side, "full", (0, 4), variable, fixed) / full
        l = 4 * t * (moment(0) + t * t * moment(0, 1, 2))
        r = 2 * x + y
        a = 1 + 2 * t * t * r + t**4 * pf
        actual = a + t**4 * (f - pf)
        assert ((u * actual + l) / (actual + u * l) - m).leading() is None
        # In a free box, the neighbouring spin need not have mean m.
        near = series(side, "full", (0,), variable, fixed) / full
        numerator, denominator = c - u * near, 1 - u * m
        if variable == "z":
            # Both vanish at saturation. After cancelling z, the last
            # coefficient is unavailable and is excluded from the comparison.
            assert numerator.a[0] == denominator.a[0] == 0 and denominator.a[1] > 0
            numerator, denominator = Jet(numerator.a[1:]), Jet(denominator.a[1:])
        bond = numerator / denominator
        bond_pf = t * (1 + (1 + t * t) * r + t * t * pf) / a
        result["magnetization"] = (u * a + l) / (a + u * l) - m
        diff = bond - bond_pf
        result["bond"] = Jet(diff.a[:-1]) if variable == "z" else diff
    return result


def prediction(kind, variable, fixed):
    if variable == "w":
        u = (1 - fixed) / (1 + fixed)
        p = (1 - u * u) ** 7
        # K = w/2 + O(w^2)
        return {
            "defect": (6, u * u * p / 8),
            "magnetization": (11, u**3 * p * (1 - u * u) / 64),
            "bond": (9, u * u * p / 64),
        }
    q = fixed
    t = (1 - q) / (1 + q)
    d = 32 * q ** (16 if kind == "square" else 14) * (1 - q * q) ** 6
    return {
        "defect": (7, d),
        "magnetization": (8, 16 * t**5 * (1 + t * t) * d / (1 + t) ** 8),
        "bond": (
            7,
            t**3 * (1 - t * t) * (1 + 3 * t * t) * d / (1 + 6 * t * t + t**4) ** 2,
        ),
    }


if __name__ == "__main__":
    for size, shape in ((6, "square"), (7, "hole")):
        for var in ("w", "z"):
            values = direct_test(size, shape, var, Q(1, 2))
            expected = prediction(shape, var, Q(1, 2))
            for label, v in values.items():
                print(
                    size, shape, var, label, v.leading(), expected[label] == v.leading()
                )
