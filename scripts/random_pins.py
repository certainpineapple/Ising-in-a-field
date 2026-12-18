"""Small periodic graphs. Enumerate spin states and all field subsets independently."""

import math
import numpy as np


class Pins:
    def __init__(self, width, height, coupling):
        n = self.n = width * height
        self.mask = np.arange(1 << n)
        self.sites = (self.mask[:, None] >> np.arange(n)) & 1
        self.count = self.sites.sum(axis=1)
        s = self.spins = 1.0 - 2 * self.sites
        grid = s.reshape(-1, height, width)
        bonds = np.sum(
            grid * (np.roll(grid, 1, axis=1) + np.roll(grid, 1, axis=2)), axis=(1, 2)
        )
        self.w = np.exp(coupling * bonds)
        self.w /= np.sum(self.w)
        self.cavity = (self.mask & 1) == 0

    def local(self, a):
        # Rows correspond to mark subsets P, columns to spin configurations.
        minus = self.sites @ self.sites.T
        z = (1.0 - a) ** minus * (1.0 + a) ** (self.count[:, None] - minus) * self.w
        d = z.sum(axis=1)
        s = self.spins[:, 0]
        mean = self.spins.mean(axis=1)
        mag = (z @ mean) / d
        loc = (z @ s) / d
        response = self.n * ((z @ (s * mean)) / d - loc * mag)
        return d, mag, loc, response

    def report(self, v, a, data=None):
        if not 0 <= v <= a <= 1 or a == 0:
            raise ValueError("need 0 <= v <= a <= 1 and a>0")
        d, mag, loc, response = self.local(a) if data is None else data
        t = v / a
        w = t**self.count * (1.0 - t) ** (self.n - self.count)
        cav = self.cavity
        k = self.count[cav]
        wc = t**k * (1.0 - t) ** (self.n - 1 - k)
        x = loc[cav]
        y = response[cav]
        f = np.dot(w, np.log(d)) / self.n
        m = np.dot(w, mag)
        g = np.log1p(a * x) - a * x / (1 + a * x)
        return dict(
            F=f,
            M=m,
            ann_F=np.log(w @ d) / self.n,
            ann_M=(w * d) @ mag / (w @ d),
            F_v=wc @ np.log1p(a * x) / a,
            F_a=-v * (wc @ g) / a**2,
            M_v=wc @ (y / (1 + a * x)),
            M_a=-v * (wc @ (x * y / (1 + a * x) ** 2)),
            mu=wc @ x,
            var=wc @ (x * x) - (wc @ x) ** 2,
        )


if __name__ == "__main__":
    for coupling, v in [(math.log(2) / 2, 1 / 3), (math.asinh(1) / 2, 0.08)]:
        model = Pins(3, 3, coupling)
        print("3x3 torus  K, v", coupling, v)
        for a in (v, (1 + v) / 2, 1.0):
            state = model.report(v, a)
            print("a=%.9f" % a, " ".join("%s=%.10f" % (k, z) for k, z in state.items()))
