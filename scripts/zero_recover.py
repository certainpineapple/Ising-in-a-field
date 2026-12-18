"""Real-field reconstruction from zero-field moments. Python integers throughout."""

from math import comb
from fractions import Fraction as F


def unscale(index, numerator, denominator, b, A=1):
    """Read the integer coefficients at the nearby rational A/2**b."""
    B = 1 << b
    D = 2 * index
    z = ((numerator << (D * b + 1)) + denominator) // (2 * denominator)
    out = [0] * (D + 1)
    for j in range(D, -1, -1):
        aj = A**j
        residue = (z * pow(aj, -1, B)) % B
        if residue >= B // 2:
            residue -= B
        if abs(residue) >= 1 << (6 * index + 3):
            raise ArithmeticError("height")
        out[j] = residue
        z, rem = divmod(z - residue * aj, B)
        if rem:
            raise ArithmeticError("residue")
    if z:
        raise ArithmeticError("unused integer")
    return out


def split(index):
    b = 18
    A = 1
    while b < 6 * index + 5:
        A = (A << (b * b - b)) + 1
        b = b * b
    return b, A


def read_fixed(index, numerator, denominator):
    b, A = split(index)
    return unscale(index, numerator, denominator, b, A)


def test_fixed_inputs(table):
    """Generate test evaluations with a deliberately separate fixed point Horner pass."""
    count = 0
    for n, poly in enumerate(table[1:], 1):
        b, A = split(n)
        bits = 2 * n * b + 15 + (2 * n).bit_length()
        unit = 1 << bits
        # Truncated Y*: include every dyadic summand that fits the working precision.
        y = 0
        step = 18
        while step <= bits:
            y += 1 << (bits - step)
            step = step * step
        val = 0
        for x in reversed(poly):
            val = (val * y >> bits) + (x << bits)
        # Validate the absolute evaluation error by the rational distance to A/B.
        exact = sum(c * A**j << (b * (2 * n - j)) for j, c in enumerate(poly))
        err = abs(val - (exact << (bits - 2 * n * b)))
        assert err < 1 << (bits - 2 * n * b - 5)
        assert (16 * n * n << (2 * n * b + 5)) < 1 << (b * b)
        assert read_fixed(n, val, unit) == poly
        count += 1
    return count


def settings(N):
    if N < 1:
        raise ValueError("N")
    return N * N, 12 * (2 * N + 1) ** 2


def box(N, R=None, parameters=None):
    """Unnormalized binomial moments at h=0, plus boundary.
    The center-negative numerator omits the marked site's factor (1+t).
    No coefficient of an expansion about infinite field is read here.
    """
    M, b = settings(N) if parameters is None else parameters
    R = N - 1 if R is None else R
    if not (N - 1 <= R <= 8 * N):
        raise ValueError("radius must be between N-1 and 8N")
    width = 2 * R + 1
    height = width
    half = b // 2
    count = 1 << width
    zero = [0] * M
    start = [zero[:] for _ in range(count)]
    start[0][0] = 1

    def row_step(arr, r, marked):
        # Top or previous row. Agreement has integer weight 2**half.
        for j in range(width):
            bit = 1 << j
            for l in range(0, count, bit * 2):
                for mask in range(l, l + bit):
                    a, b = arr[mask], arr[mask + bit]
                    arr[mask] = [(x << half) + y for x, y in zip(a, b)]
                    arr[mask + bit] = [x + (y << half) for x, y in zip(a, b)]
        for mask, vec in enumerate(arr):
            if marked and r == R and not mask >> R & 1:
                arr[mask] = zero[:]
                continue
            walls = (mask ^ (mask << 1)).bit_count()
            matches = width + 1 - walls
            if r == height - 1:
                matches += width - mask.bit_count()
            v = [x << (matches * half) for x in vec]
            order = mask.bit_count() - int(marked and r == R)
            for _ in range(order):
                v = [v[0]] + [x + y for x, y in zip(v, v[1:])]
            arr[mask] = v

    for r in range(R):
        row_step(start, r, False)

    def finish(marked):
        arr = start[:]
        for r in range(R, height):
            row_step(arr, r, marked)
        return list(map(sum, zip(*arr)))

    return finish(True), finish(False)


def data(N, R=None):
    """Return all zero-field inputs rounded down recursively to a common dyadic scale."""
    M, b = settings(N)
    R = N - 1 if R is None else R
    V = (2 * R + 1) ** 2
    B, D = box(N, R)
    assert D[0] > 0 and B[0] >= 0
    bits = 2 * N * b + (V + 1) * M + M + 8
    u = []
    for k in range(M):
        v = (B[k] << bits) - sum(D[i] * u[k - i] for i in range(1, k + 1))
        u.append(v // D[0])
    return u, bits


def decode_moments(N, u, bits):
    M, b = settings(N)
    if len(u) != M:
        raise ValueError("number of inputs")
    ans = [[0]]
    for n in range(1, N + 1):
        z = sum((-1) ** (k + 1 - n) * comb(k, n - 1) * u[k] for k in range(n - 1, M))
        ans.append(unscale(n, z, 1 << bits, b))
    return ans


def recover(N, R=None):
    return decode_moments(N, *data(N, R))


def ell(j, n, M):
    return sum(
        (-1) ** (k + 1 - n) * comb(k, n - 1) * comb(j - 1, k) for k in range(n - 1, M)
    )


def checks():
    # Perturbation, nested boxes, single-temperature and moment bounds.
    assert F(8 * 50**3, 16**38) < F(1, 10**39)
    assert F(24, 256) < F(1, 8)
    for l in range(4, 80):
        assert 2 * l**3 <= 4**l
    u = F(105, 1024)
    assert F(2, 3) * u**4 / (1 - u) < F(3, 32)
    assert F(1, 24) * u**4 * (4 - 3 * u) / (1 - u) ** 2 < F(1, 17)
    for N in range(1, 65):
        M, b = settings(N)
        m = 2 * N + 1
        V = (16 * N + 1) ** 2
        H = 32 * V**2
        assert H * 4**M < 1 << (b - 1)
        assert 2 * H**m * 16**M < 1 << (b - 5)
        assert 12 * 2**M * (128 * (8 * N + 1) ** 2) ** M * 24 ** (8 * N + 1) < 1 << (
            b * (2 * N) + b // 2 - 5
        )
    for M in range(1, 17):
        for n in range(1, M + 1):
            for j in range(1, M + 12):
                prod = F(1)
                for k in range(1, M + 1):
                    if n != k:
                        prod *= F(j - k, n - k)
                assert ell(j, n, M) == prod
    return True


if __name__ == "__main__":
    import argparse
    from time import perf_counter

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--order", type=int, default=3)
    p.add_argument("--radius", type=int)
    opt = p.parse_args()
    if not 1 <= opt.order <= 46:
        p.error("comparison table covers orders 1 through 46")
    start = perf_counter()
    checks()
    u, bits = data(opt.order, opt.radius)
    a = decode_moments(opt.order, u, bits)
    print(
        "zero-field count",
        len(u),
        "bits",
        bits,
        "polynomials",
        a,
        "seconds",
        perf_counter() - start,
        flush=True,
    )
    # The reference file is loaded only after recovery.
    from pressure_inverse import series_table

    table = series_table()
    assert a == table[: opt.order + 1]
    print("coefficient comparison passed", sum(map(len, a[1:])))
    print(
        "single auxiliary temperature, integer decoding stage", test_fixed_inputs(table)
    )
