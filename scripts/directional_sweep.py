"""Anisotropic field-series evaluation with the bidirectional tensor compression."""

from fractions import Fraction as Q
from corner_sweep import Sweep, step_box


class Directional(Sweep):
    """Site weight w, negative-negative bond factors 1+u and 1+v."""

    def __init__(self, u, v, k, prime=0):
        super().__init__(1, k, prime)
        self.A = self.cast(1 + u)
        self.W = self.cast(1 + v)

    def update(self, A, w, full=False):
        n = self.n if full else self.t
        B = []
        for i, (h, c) in enumerate(zip(A, w, strict=True)):
            l, r = h.shape[1], h.shape[-1]
            L, R = 1 + int(i > 0), 1 + int(i + 1 < len(w))
            z = self.zeros(n, L, l, 2, R, r)
            z[: self.t, :, :, 0, 0, :] = self.red(h[:, :, 0, :] + h[:, :, 1, :])[
                :, None, :, :
            ]
            if c:
                d = min(self.t, n - 1)
                e = self.red(
                    self.red(h[:d, :, 0, :] + self.W * h[:d, :, 1, :]) * self.cast(c)
                )
                z[1 : d + 1, 0, :, 1, R - 1, :] = e
                if L == 2:
                    z[1 : d + 1, 1, :, 1, R - 1, :] = self.red(e * self.A)
            B.append(z.reshape(n, L * l, 2, R * r))
        return B


def product(a, b, j, p):
    c = [sum(a[k] * b[i - k] for k in range(i + 1)) for i in range(j + 1)]
    return [x % p for x in c] if p else c


def coefficients(n, u, v, p=0):
    if p and p <= 2 * n:
        raise ValueError("use a prime > 2n")
    k = (n + 2) // 2
    sweep = Directional(u, v, k, p)
    J = [int(c) if p else Q(c) for c in sweep.ratio(*step_box(k))]
    s = sweep.cast((1 + u) * (1 + v))
    two = product(J, J, n, p)
    power = J[: n + 1]
    ans = [0]
    for j in range(1, n + 1):
        num = s * power[j - 1] - power[j]
        ans.append(num * pow(2 * j - 1, -1, p) % p if p else Q(num, 2 * j - 1))
        power = product(power, two, n, p)
    return ans, max(map(len, sweep.ranks), default=1)


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=11)
    ap.add_argument("--u", type=int, default=3)
    ap.add_argument("--v", type=int, default=7)
    ap.add_argument("--prime", type=int, default=1000003)
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    c, r = coefficients(a.n, a.u, a.v, a.prime)
    print("order", a.n, "rank", r, "last", c[-1])
    if a.check:
        from directional_inverse import direct

        old = direct(a.n, a.u, a.v)
        if a.prime:
            old = [v % a.prime for v in old]
        if old != c:
            raise ArithmeticError("rectangle disagreement")
        print("matched", len(c) - 1)
