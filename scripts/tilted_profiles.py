"""Contract a tilted Ising strip by alternating integer and half-integer columns."""

from fractions import Fraction as F
from boundary_profiles import Strips


class TiltedStrips(Strips):
    nu = 2

    def periodic(self, length, count=0, prefix=0):
        return self._sum(length, None, None, count, prefix)

    def fixed(self, length, x, y, count=0, prefix=0):
        a, b = self._ends(x, y, count)
        return self._sum(length, a, b, count, prefix)

    def _build(self, l, cyclic):
        a, b = self.q.numerator, self.q.denominator
        u, v = self.X.numerator, self.X.denominator
        w = l if cyclic else l - 1
        bound = (v ** (l + w) * b ** (4 * l)) ** self.n
        # One integer lane per starting column. At most (2^w 2^l)^n paths
        # contribute to any partial sum and each path has weight <= bound.
        bits = bound.bit_length() + (w + l) * self.n + 2
        size = 1 << l
        fields = [u ** i.bit_count() * v ** (l - i.bit_count()) for i in range(size)]
        pos = 0 if cyclic else l // 2
        weights = {}
        for bot in [None] if cyclic else [0, 1]:
            for mark in (None, 0, 1):
                weights[bot, mark] = [
                    (fields[i] if cyclic else fields[i >> 1] // v)
                    if (bot is None or i & 1 == bot)
                    and (mark is None or i >> pos & 1 == mark)
                    else 0
                    for i in range(size)
                ]
        aa, ab, bb = a * a, a * b, b * b
        circuits = []
        for last in (0, 1):
            gates = []
            for p in range(l):
                half = 1 << p
                for base in range(0, size, 2 * half):
                    other = ((base >> (p + 1)) & 1) if p + 1 < l else last
                    co = (ab, aa, ab, bb) if other else (bb, ab, aa, ab)
                    for i in range(base, base + half):
                        gates.append((i, i + half, *co))
            circuits.append(gates)

        def apply(vec, top, transpose):
            def open_gate(z, fixed):
                if not transpose:
                    for i, j, c, d, e, f in circuits[fixed]:
                        x, y = z[i], z[j]
                        z[i], z[j] = c * x + d * y, e * x + f * y
                else:
                    for i, j, c, d, e, f in reversed(circuits[fixed]):
                        x, y = z[i], z[j]
                        z[i], z[j] = c * x + e * y, d * x + f * y
                return z

            if top is not None:
                return open_gate(vec, top)
            if not transpose:
                z0 = open_gate([v if i % 2 == 0 else 0 for i, v in enumerate(vec)], 0)
                z1 = open_gate([v if i % 2 else 0 for i, v in enumerate(vec)], 1)
                return [x + y for x, y in zip(z0, z1)]
            z0 = open_gate(vec[:], 0)
            z1 = open_gate(vec, 1)
            return [z1[i] if i % 2 else z0[i] for i in range(size)]

        return bound, bits, fields, weights, apply

    def _contract(self, l, left, right, count, prefix):
        self.calls += 1
        self.max_width = max(self.max_width, l)
        cyclic = left is None
        if (
            l < 1
            or not 0 <= count <= self.n
            or not 0 <= prefix < (1 << count)
            or (not cyclic and count and l % 2)
        ):
            raise ValueError("invalid length or prefix")
        den, bits, field, weights, gate = self._basis(l, cyclic)
        size = 1 << l

        def top(i):
            return None if cyclic else (right >> i) & 1

        fac = [
            weights[
                None if cyclic else (left >> i) & 1,
                (prefix >> i) & 1 if i < count else None,
            ]
            for i in range(self.n)
        ]
        roots = [i for i, c in enumerate(fac[0]) if c]
        # Pack in batches, bounding the extra space in long strips.
        batch = max(1, min(len(roots), 2**26 // (bits * size)))
        mask = (1 << bits) - 1
        total = 0
        for start in range(0, len(roots), batch):
            part = roots[start : start + batch]
            vec = [0] * size
            for lane, j in enumerate(part):
                vec[j] = fac[0][j] << (bits * lane)
            for col in range(self.n):
                vec = gate(vec, top(col), False)
                vec = [x * c for x, c in zip(vec, field)]
                vec = gate(vec, top((col + 1) % self.n), True)
                if col + 1 < self.n:
                    vec = [x * c for x, c in zip(vec, fac[col + 1])]
            total += sum(
                (vec[j] >> (bits * lane)) & mask for lane, j in enumerate(part)
            )
        return F(total, den)
