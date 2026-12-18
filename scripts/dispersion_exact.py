"""Check the two strong-field expansions from the original row transfer matrix.

Run with `python -B dispersion_exact.py` in this directory.
Requires Python 3.10+ and SymPy. Tested on Python 3.12.10 with SymPy 1.14.0.
No project modules or data files are required. All arithmetic is exact in Q(i).

These six width-eight calculations are finite checks. They do not justify the
large-width limit or the uniform error estimates of the analytic argument.
"""

from sympy import I, Rational, zeros


def sector_pencil(n, omega, q, p):
    """Return the first three matrix coefficients of A(X) and J(X).

    The reduced row matrix in a nonsymmetric diagonal gauge has entries
    X^|S| q^(w(S)+|S symmetric_difference T|), where w counts row interfaces.
    Orbit coordinates give a wave of phase omega per translated configuration.
    A shorter orbit is present only when its length is a multiple of the
    order of omega.

    Write the eigenvalue as X^p y(X) and divide the row for S by
    X^min(|S|,p). The resulting equation is A(X)v = y(X) J(X)v.
    For |S| > p+2 the left row vanishes modulo X^3 and the right row
    is y(X) v_S. Since y(0) is nonzero, v_S vanishes modulo X^3 too.
    This permits dropping precisely those rows and columns at this order.
    """
    assert p in (0, 1, 2) and omega**n == 1
    mask = (1 << n) - 1

    def rotate(x):
        return ((x << 1) & mask) | (x >> (n - 1))

    seen = set()
    orbits = []
    for x in range(1 << n):
        if x in seen or x.bit_count() > p + 2:
            continue
        orbit = [x]
        while rotate(orbit[-1]) != x:
            orbit.append(rotate(orbit[-1]))
        seen.update(orbit)
        if omega ** len(orbit) == 1:
            orbits.append(orbit)

    size = len(orbits)
    A = [zeros(size) for _ in range(3)]
    J = [zeros(size) for _ in range(3)]
    for row, orbit in enumerate(orbits):
        x = orbit[0]
        count = x.bit_count()
        walls = (x ^ rotate(x)).bit_count()
        J[max(0, p - count)][row, row] = 1
        for col, target in enumerate(orbits):
            A[max(0, count - p)][row, col] = sum(
                omega**a * q ** (walls + (x ^ z).bit_count())
                for a, z in enumerate(target)
            )
    return A, J


def eigenvalue_series(n, omega, q, p):
    """Solve the scaled eigenproblem recursively at a simple leading root."""
    Y = q**2
    leading = (1, Y * (1 - Y), Y * (1 - Y) ** 2)[p]
    A, J = sector_pencil(n, omega, q, p)
    size = A[0].rows
    H = A[0] - leading * J[0]
    kernel = H.nullspace()
    assert len(kernel) == 1, (n, omega, q, p, len(kernel))
    v = kernel[0]
    pivot = next(i for i in range(size) if v[i] != 0)
    v = v / v[pivot]

    # Fix one coordinate of v(X) to one. The extra column multiplies the
    # unknown scalar y_t in the equation at order t.
    constraint = zeros(1, size + 1)
    constraint[0, pivot] = 1
    bordered = H.row_join(-J[0] * v).col_join(constraint)
    inverse = bordered.inv()
    values = [leading]
    vectors = [v]
    for t in (1, 2):
        rhs = zeros(size, 1)
        for j in range(1, t + 1):
            rhs -= A[j] * vectors[t - j]
        for i in range(t):
            for j in range(t - i + 1):
                if j < t:
                    rhs += values[i] * J[t - i - j] * vectors[j]
        solution = (inverse * rhs.col_join(zeros(1, 1))).applyfunc(lambda z: z.expand())
        values.append(solution[size])
        vectors.append(solution[:size, :])

    # Independently collect every coefficient of A v - y J v through X^2.
    for t in range(3):
        residual = zeros(size, 1)
        for j in range(t + 1):
            residual += A[j] * vectors[t - j]
            for i in range(t - j + 1):
                residual -= values[i] * J[j] * vectors[t - j - i]
        assert residual.applyfunc(lambda z: z.expand()) == zeros(size, 1)
    return values


def check():
    """Check the three nonconstant coefficients of the strong-field expansions."""
    n = 8
    print("n  q  k  [X] r1/(alpha X)  [X] r2/(beta X^2)  [X^2] r2/(beta X^2)")
    for q in (Rational(1, 2), Rational(2, 3)):
        Y = q**2
        alpha, beta = Y * (1 - Y), Y * (1 - Y) ** 2
        ground = eigenvalue_series(n, 1, q, 0)
        for omega, label in ((1, "0"), (I, "pi/2"), (-1, "pi")):
            single = eigenvalue_series(n, omega, q, 1)
            pair = eigenvalue_series(n, omega, q, 2)
            cosine = (omega + omega**3) * Rational(1, 2)
            # Divide both excited eigenvalues by the same zero-momentum root.
            first = single[1] / alpha - ground[1]
            second = pair[1] / beta - ground[1]
            quadratic = pair[2] / beta - second * ground[1] - ground[2]
            actual = (first, second, quadratic)
            predicted = (
                2 * Y * (1 - 2 * Y) + 2 * alpha * cosine,
                -4 * Y**2,
                Y**2 * (19 * Y**2 - 12 * Y + 3 + 2 * (1 - Y) * cosine),
            )
            assert actual == predicted, (n, q, label, actual, predicted)
            print(n, q, label, *actual)
    print("All six exact comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so coefficient checks remain enabled.")
    check()
