"""Exact certificates for completed critical equations and separate mpmath checks."""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json
from intervals import decimal
from inverse_sign import certify, verify, critical_J
from inverse_uniform import Critical, exp_list, pure_tail

REPORT = Path(__file__).resolve().parents[1] / "output" / "checks" / "critical.json"


def root_floor(q, power, digits):
    unit = 10**digits
    goal = q.numerator * unit**power // q.denominator
    if q <= 0 or power < 1:
        raise ValueError("expected positive inputs")
    l, r = 0, 1 << ((goal.bit_length() + power - 1) // power)
    while r - l > 1:
        m = (r + l) // 2
        if m**power <= goal:
            l = m
        else:
            r = m
    if not l**power <= goal < (l + 1) ** power:
        raise ArithmeticError("integer root")
    return F(l, unit)


def amplitude(interval, digits=17):
    a, b = interval
    if not 0 < a <= b:
        raise ArithmeticError("coefficient")
    scale = F(8, 15) ** 15
    return root_floor(scale / b**8, 15, digits), root_floor(
        scale / a**8, 15, digits
    ) + F(1, 10**digits)


def show(interval, digits):
    return [decimal(interval[0], digits, False), decimal(interval[1], digits, True)]


def exact():
    L, T, margin = verify()
    if margin <= F(24347, 10**5):
        raise ArithmeticError("two powers")
    result = {
        "N": 46,
        "degree": 8,
        "bits": 150,
        "J0": show(critical_J()[:2], 35),
        "two": {
            "L": show(L, 16),
            "T": show(T, 16),
            "floor": decimal(margin, 12, False),
        },
        "equations": [],
    }
    for k in range(2, 6):
        c, m = certify(k=k)
        if m <= F(2423, 10000):
            raise ArithmeticError("insufficient lower bound")
        if k == 2 and c != [L, T]:
            raise ArithmeticError("two exact solvers differ")
        result["equations"].append(
            dict(
                exponents=list(map(str, exp_list(k))),
                multipliers=[show(i, 20) for i in c],
                floor=decimal(m, 12, False),
                amplitude=show(amplitude(c[0]), 17),
            )
        )
    return result


def numerical():
    from mpmath import mp

    with mp.workdps(75):

        def fmt(z):
            return mp.nstr(z, 12)

        data = {"precision": 75, "order_comparison": [], "weak_field": []}
        for n in (24, 32, 40, 46):
            data["order_comparison"].append(
                dict(n=n, algebraic=fmt(Critical(n).amplitude), pure=fmt(pure_tail(n)))
            )
        for k in range(2, 6):
            f = Critical(k=k)
            for h in ("1e-42", "1e-72", "1e-6", "0.01", "0.2", "1"):
                x = mp.mpf(h)
                delta, M = f.solve(x, 210)
                diff = abs(M / x ** (mp.mpf(1) / 15) - f.amplitude)
                data["weak_field"].append(
                    dict(
                        k=k,
                        h=h,
                        dp=fmt(delta),
                        M=fmt(M),
                        distance_to_own_amplitude=fmt(diff)
                        if diff > mp.mpf("1e-50")
                        else "below display threshold",
                    )
                )
        return data


if __name__ == "__main__":
    pa = ArgumentParser(description=__doc__)
    pa.add_argument("--write", action="store_true")
    pa.add_argument("--exact-only", action="store_true")
    args = pa.parse_args()
    if args.exact_only and args.write:
        pa.error("need both parts to publish")
    result = {"rational": exact()}
    if not args.exact_only:
        result["floating"] = numerical()
    if args.write:
        REPORT.write_text(
            json.dumps(result, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    saved = json.loads(REPORT.read_text(encoding="utf8"))
    for key, value in result.items():
        if value != saved[key]:
            raise ArithmeticError("report differs in " + key)
        print("verified", key)
    for r in result["rational"]["equations"]:
        print(len(r["exponents"]), r["floor"], *r["amplitude"])
