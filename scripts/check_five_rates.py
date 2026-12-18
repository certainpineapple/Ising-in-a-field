"""Finite rational test for the rotated four-cover probability."""

from fractions import Fraction as F
from five_tori import traces, weights, bounds
from intervals import ln_bounds, decimal


def reduced_J(m, raw, bits):
    ans = [0, 0]
    for key, w in weights.items():
        L, H = ln_bounds(raw[key][0], bits)
        factor = F(w, int(key[1]) * m * m)
        ans[0] += factor * (L if w > 0 else H)
        ans[1] += factor * (H if w > 0 else L)
    return ans


def rotated_ratio(m, q, X, bits=130):
    """Return (exact positive rank-two probability, rational interval for Q)."""
    small = traces(m, q, X)
    large = traces(2 * m, q, X)
    base = small["D2"][0]
    axis = small["D4"][0]
    dual = large["R1"][0]
    cover = large["D2"][0]
    prob = 1 - (2 * axis**2 + dual**2 - 2 * cover) / base**4
    assert 0 < prob <= 1 and base**2 >= max(axis, dual)
    assert min(axis, dual) ** 2 >= cover
    bits = max(bits, prob.denominator.bit_length() - prob.numerator.bit_length() + 55)
    l, h = reduced_J(m, small, bits)
    u, v = reduced_J(2 * m, large, bits)
    scale = 8 * m * m / prob
    return prob, (scale * (u - h), scale * (v - l))


def small_counterexample():
    q = X = F(1, 2)
    a = bounds(3, q, X, bits=130)
    b = bounds(8, q, X, bits=130)
    z = X**24
    # First pair uses only matching through order 23, second uses all bounds.
    return (
        a["J"][0] - b["J"][1] - 12 * z / (24 * (1 + z)),
        b["J_H"][0] - a["J_H"][1] - 24 * z / (1 + z) ** 2,
        a["J"][0] - b["p"][1],
        b["M"][0] - a["J_H"][1],
    )


if __name__ == "__main__":
    print(
        "lower bounds",
        *[decimal(v, 18, False) for v in small_counterexample()],
        flush=True,
    )
    for q, X in ((F(1, 2), F(1, 3)), (F(1, 2), F(5, 6)), (F(2, 3), F(9, 10))):
        for m in (3, 4, 5):
            p, (a, b) = rotated_ratio(m, q, X)
            print(q, X, m, decimal(a, 8, False), decimal(b, 8, True), flush=True)
