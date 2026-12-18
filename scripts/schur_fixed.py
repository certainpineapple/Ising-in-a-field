"""Enclose the exact Schur parameters by outward-rounded dyadic intervals.
The two final rational continued fractions use parameter monotonicity.
"""

from fractions import Fraction as F


def parameters(jets, bits, accuracy):
    unit = 1 << bits
    zero = (0, 0)

    def box(x):
        y = x * unit
        return y // 1, -((-y) // 1)

    def add(a, b):
        return a[0] + b[0], a[1] + b[1]

    def sub(a, b):
        return a[0] - b[1], a[1] - b[0]

    def mul(a, b):
        x, y = a
        u, v = b
        p = x * u, x * v, y * u, y * v
        return min(p) >> bits, -((-max(p)) >> bits)

    def div(a, b):
        if b[0] <= 0 <= b[1]:
            raise ArithmeticError("increase working precision")
        return (
            min((x << bits) // y for x in a for y in b),
            -min(((-x) << bits) // y for x in a for y in b),
        )

    def step(t, node, center, c):
        x, y = list(t), list(t)
        x[0], y[0] = sub(x[0], c), add(y[0], c)
        if node == center:
            # The discarded coefficient is identically zero (same value).
            x, y = x[1:], y[:-1]
        l = box(1 - node * center)
        u, v = box(center), box(node - center)
        p = [sub(mul(l, x[i]), mul(u, x[i - 1]) if i else zero) for i in range(len(x))]
        if node != center:
            y = [add(mul(v, y[i]), y[i - 1] if i else zero) for i in range(len(y))]
        den = [sub(a, b) for a, b in zip(y, p)]
        ans = []
        for i in range(len(p)):
            z = add(y[i], p[i])
            for j in range(i):
                z = sub(z, mul(ans[j], den[i - j]))
            ans.append(div(z, den[0]))
        return ans

    todo = [(a, list(map(box, t))) for a, t in jets if t]
    out = []
    while todo:
        a, t = todo.pop(0)
        c = t[0]
        if c[0] <= 0 or ((c[1] - c[0]) << accuracy) > c[0]:
            raise ArithmeticError("insufficient relative accuracy")
        out.append((a, F(c[0], unit), F(c[1], unit)))
        todo = [(x, step(j, x, a, c)) for x, j in todo]
        if len(t) > 1:
            todo.append((a, step(t, a, a, c)))
    return out


def fixed_interval(jets, w, accuracy=100):
    from thermal_schur import interval, reduce_jets

    if accuracy < 1:
        raise ValueError("positive accuracy required")
    bits = max(128, accuracy + 48)
    for _ in range(5):
        try:
            p = parameters(jets, bits, accuracy)
        except ArithmeticError:
            bits *= 2
            continue
        return (
            interval([(a, l) for a, l, h in p], w)[0],
            interval([(a, h) for a, l, h in p], w)[1],
        )
    # Handles exact equality cases, which rounding cannot certify.
    return interval(reduce_jets(jets), w)
