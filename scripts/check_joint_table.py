"""Reproduce radial and mixed interval widths and compare to width-nine reference traces."""

from fractions import Fraction as F
from joint_moments import certificate
from helical_bounds import reference


def widths(t):
    return [t[key][1] - t[key][0] for key in ("p", "M")]


def main():
    cases = [
        (6, 18, "1/4", "1/12", ["8.09e-15", "6.34e-22", "1.18e-12", "9.15e-20"]),
        (7, 19, "1/4", "1/3", ["1.21e-11", "3.07e-16", "1.95e-9", "4.78e-14"]),
        (6, 25, "9/25", "3/5", ["3.78e-6", "8.40e-9", "1.10e-3", "2.00e-6"]),
        (7, 30, "9/25", "3/5", ["1.04e-7", "8.15e-11", "3.23e-5", "2.31e-8"]),
    ]
    refs = {}
    for m, n, y, x, cap in cases:
        Y, X = F(y), F(x)
        full = certificate(m, n, Y, X, bits=180)
        radial = certificate(m, n, Y, X, bits=180, radial=True)
        pa, ma = widths(radial)
        pb, mb = widths(full)
        actual = [pa, pb, ma, mb]
        assert all(0 < z <= F(bound) for z, bound in zip(actual, cap)), list(
            map(float, actual)
        )
        if (Y, X) not in refs:
            refs[Y, X] = reference(Y, X, 9, 180)
        for name, r in zip(("p", "M"), refs[Y, X]):
            for test in (full, radial):
                lo, hi = test[name]
                assert max(r.l, lo) <= min(r.h, hi)
                if n == 18:
                    assert lo <= r.l <= r.h <= hi
        if n == 18:
            assert (radial["rank"], full["rank"]) == (3, 6)
            assert pa > 10**7 * pb and ma > 10**7 * mb
        print(m, n, y, x, *[f"{float(v):.8g}" for v in actual], flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
