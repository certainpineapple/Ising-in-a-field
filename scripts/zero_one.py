"""Recover integer pressure coefficients from one scaled zero-field derivative."""

from zero_recover import box


def parameters(N):
    if N < 1:
        raise ValueError("N")
    M = N * N
    h = (32 * (16 * N + 1) ** 4 - 1).bit_length()
    d = (2 * N).bit_length()
    k = M * (2 * N * h + 4)
    b = 2 * (((2 * N + 1) * h + (2 * d + 6) * k + 9) // 2)
    return h, d, k, b


def one_response(N, R=None):
    """Return a dyadic enclosure center for a SINGLE scaled derivative of order k."""
    R = N - 1 if R is None else R
    h, d, k, b = parameters(N)
    V = (2 * R + 1) ** 2
    bits = 2 * N * b + (V + 2) * k + (k + 1) * k.bit_length() + 10
    A, D = box(N, R, (V + 1, b))
    # Coefficients of P(X)/X at X=1, rounded down at each step.
    u = []
    for i in range(k + 1):
        v = (A[i] << bits) if i <= V else 0
        v -= sum(D[j] * u[i - j] for j in range(1, min(V, i) + 1))
        u.append(v // D[0])
    powers = [j**k for j in range(1, k + 2)]
    res = 0
    for coeff in u:
        res += powers[0] * coeff
        powers = [y - x for x, y in zip(powers, powers[1:])]
    return res, bits


def nearest(num, den):
    return (2 * num + den) // (2 * den)


def from_one(N, s, bits):
    h, d, k, b = parameters(N)
    B = 1 << b
    value = nearest(s << (2 * N * b), 1 << bits)
    out = [[0]] + [[0] * (2 * n + 1) for n in range(1, N + 1)]
    for l in range(2 * N, 0, -1):
        row = (value + B // 2) % B - B // 2
        value = (value - row) // B
        for j in range(l * l // 4, 0, -1):
            step = j**k
            coeff = nearest(row, step)
            assert abs(coeff) <= 1 << (h * l)
            row -= coeff * step
            if j <= N:
                if l > 2 * j:
                    assert coeff == 0
                else:
                    out[j][l] = coeff
        if row:
            raise ArithmeticError("area decoding")
    if value:
        raise ArithmeticError("perimeter decoding")
    return out


def check_bounds():
    # A ceiling cannot be dropped at N=19.
    assert parameters(19)[0] == 39 and (1 << 39) > (1 << 22) * 19**4
    for N in range(1, 1025):
        h, d, k, b = parameters(N)
        assert 2**h < (1 << 23) * N**4 and h <= 10 * (2 * N + 1)
        assert k <= 64 * N**4
        assert b >= h * (2 * N + 1) + 2 * d * k + 8
        assert b % 2 == 0
        r = 8 * N + 1
        # Bound factorial and powers by powers of two, no giant integers.
        assert (
            4 + k * (k.bit_length() + 5 + 2 * (r - 1).bit_length()) + 5 * r + 5
            < b * (2 * N) + b // 2
        )
    return True


if __name__ == "__main__":
    import argparse
    from time import perf_counter

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--order", type=int, default=2)
    args = p.parse_args()
    if not 1 <= args.order <= 46:
        p.error("comparison table covers orders 1 through 46")
    start = perf_counter()
    check_bounds()
    N = args.order
    print("parameters", parameters(N), flush=True)
    val, bits = one_response(N)
    got = from_one(N, val, bits)
    print(
        "one input, internal bits",
        bits,
        "results",
        got,
        "seconds",
        perf_counter() - start,
    )
    from pressure_inverse import series_table

    assert got == series_table()[: N + 1]
    print("exact comparison passed")
