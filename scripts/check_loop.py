"""Reproduce the loop table statistics, return tests and field intervals."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json

import loop_core as core
import loop_disk as disk
import loop_field as lens
from intervals import decimal

OUT = Path(__file__).resolve().parents[1] / "output/checks/loop.json"


def enclosure(x):
    return [decimal(x, 46, False), decimal(x, 46, True)]


def endpoints(data):
    out = {}
    for k in ("p", "M"):
        lo, hi = data[k]
        if lo > hi:
            raise ArithmeticError(k)
        out[k] = [decimal(lo, 46, False), decimal(hi, 46, True)]
        out[k + "_width"] = enclosure(hi - lo)
    return out


def sample(a, v):
    return {"a": str(a), "v": str(v)}


def report():
    ref = json.loads(core.TABLE.read_text(encoding="ascii"))
    tab = core.read()
    if list(tab) != list(range(2, 10)):
        raise ArithmeticError("orders")
    cap = max(core.height(b) for b in tab)
    modulus = prod(ref["primes"])
    if modulus <= 2 * cap:
        raise ArithmeticError("lift")
    count = core.check(tab)
    if count != 60:
        raise ArithmeticError("returns")
    data = dict(
        b_2_to_12_degrees=[len(core.den(b)) - 1 for b in range(2, 13)],
        height_bits=cap.bit_length(),
        modulus_bits=modulus.bit_length(),
        prime_count=len(ref["primes"]),
        order_9_count=len(tab[9][0]),
        returns_mod_65521=count,
        q3_w3=core.droplet(3, 3, 3),
        comparisons=[],
    )
    for a, v in [(F(1, 16), F(9, 128)), (F(1, 8), F(5, 32)), (F(1, 5), F(17, 80))]:
        combined, method = lens.compare(a, v, report=False)
        direct = disk.evaluate(*lens.isotropic(a, v))
        for k in ("p", "M"):
            if (
                not combined[k][0]
                <= direct[k][0]
                <= method[k][0]
                <= method[k][1]
                <= direct[k][1]
                <= combined[k][1]
            ):
                raise ArithmeticError(("containment", a, v, k))
        data["comparisons"].append(
            dict(
                **sample(a, v),
                lens9=endpoints(combined),
                disk9=endpoints(direct),
                spectral16=endpoints(method),
            )
        )
    a, v = F(9999, 10000), F(99991, 100000)
    data["weak"] = dict(
        **sample(a, v), disk9=endpoints(disk.evaluate(*lens.isotropic(a, v)))
    )
    a, v = F(1, 4), F(499, 1000)
    u, r, s = lens.isotropic(a, v)
    w = (1 - u) ** 2 / u
    # A lower bound on the denominator of R_v certifies s>R_v.
    scale = 1 << 96

    def lower(x):
        from math import isqrt

        return F(isqrt(int(x * scale**2)), scale)

    den = lower((1 + r) ** 2 + w * r * r) + lower(r * (4 + w))
    bound = ((1 - r) / den) ** 2
    val = lens.evaluate(u, r, s)
    if not s > bound or val["ep"] <= 100000:
        raise ArithmeticError("failure example")
    data["large_tail"] = dict(
        **sample(a, v),
        vertical=str(s),
        radius_upper=decimal(bound, 46, True),
        lens_argument=enclosure(val["z"]),
        pressure_error_bound=enclosure(val["ep"]),
    )
    return data


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = report()
    text = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if args.write:
        OUT.write_text(text, encoding="utf8", newline="\n")
    if OUT.read_text(encoding="utf8") != text:
        raise ArithmeticError("changed loop report")
    print(
        "60 returns, three nested interval comparisons, weak field and large tail verified"
    )


if __name__ == "__main__":
    main()
