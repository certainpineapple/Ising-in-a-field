"""Recompute the two sufficient orders, the three finite sign certificates
and a separate numerical pressure evaluation from the inverse polynomials.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json
from mpmath import mp
from critical_series import CriticalSeries
from critical_signs import verify, default_modes
from field_filter import sufficient
from intervals import decimal

report = Path(__file__).resolve().parents[1] / "output" / "checks" / "field_series.json"


def as_mp(z):
    return mp.mpf(z.numerator) / z.denominator


def checked():
    bounds = {}
    for q in (F(2, 5), F(3, 5)):
        n, m, eta, rho = sufficient(q, 32, 3)
        if not 0 < rho <= F(1, 2**32):
            raise ArithmeticError("relative tolerance")
        bounds[str(q)] = dict(n=n, m=m, eta=str(eta), rho=str(rho))
    signs = {}
    for k in (2, 4, 6):
        C, margin = verify(46, k)
        f = CriticalSeries(46, k)
        for c, (lo, hi) in zip(f.C, C, strict=True):
            if not as_mp(lo) <= c <= as_mp(hi):
                raise ArithmeticError("cross-check of a solution coefficient")
        signs[str(k)] = {
            "m": f.r,
            "15s": default_modes[:k],
            "C": [[str(a), str(b)] for a, b in C],
            "amplitude": [decimal(C[0][0], 18, False), decimal(C[0][1], 18, True)],
            "margin_lower": decimal(margin, 10, False),
        }
    return {
        "sufficient_orders_only_32bits": bounds,
        "approximant_sign_proofs_N46": signs,
        "numerical_only": {
            "amplitudes": {
                str(j): {
                    str(k): mp.nstr(CriticalSeries(j, k).amplitude, 16)
                    for k in (2, 4, 6)
                }
                for j in (16, 32, 46)
            },
            "N46_k6_h0.01": {k: mp.nstr(y, 16) for k, y in f.solve("0.01").items()},
        },
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    with mp.workdps(100):
        data = checked()
    expected = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        report.write_text(expected, encoding="utf8", newline="\n")
    if report.read_text(encoding="utf8") != expected:
        raise ArithmeticError("field_series.json differs")
    print("Matched two sufficient orders and three order-46 sign checks.")
    for k, item in data["approximant_sign_proofs_N46"].items():
        print(k, item["amplitude"], item["margin_lower"])
