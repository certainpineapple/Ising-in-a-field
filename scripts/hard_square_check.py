"""Independent leading-Y check using open rectangles of the hard-square gas.
No cylinder or two-variable determinant identities are used.
"""

from argparse import ArgumentParser
from math import comb
from pathlib import Path
import json


def hard_rectangle_logs(width, D):
    hmax = D + 1 - width
    bits = comb(width * hmax, min(width * hmax // 2, D)).bit_length() + 2
    mask = (1 << (bits * (D + 1))) - 1
    digit = (1 << bits) - 1
    top = 1 << (width - 1)
    tail = top - 1
    state = {0: 1}
    for h in range(1, hmax + 1):
        for x in range(width):
            new = {}
            for v, z in state.items():
                w = (v & tail) << 1
                new[w] = new.get(w, 0) + z
                if not (v & top) and (not x or not v & 1):
                    new[w + 1] = (z << bits) & mask
            state = new
        if h >= width and hmax - h <= 3:
            z = sum(state.values())
            terms = [(z >> (bits * i)) & digit for i in range(D + 1)]
            c = [0]
            for i in range(1, D + 1):
                c.append(i * terms[i] - sum(c[k] * terms[i - k] for k in range(1, i)))
            yield h, c


def leading_y(D):
    out = [0] * (D + 1)
    for w in range(1, (D + 1) // 2 + 1):
        for h, terms in hard_rectangle_logs(w, D):
            k = D + 1 - w - h
            mult = (1 if w == h else 2) * (-1) ** k * comb(3, k)
            for j, x in enumerate(terms):
                out[j] += x * mult
    return out


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("D", type=int)
    p.add_argument("--table", type=Path)
    args = p.parse_args()
    coeff = leading_y(args.D)
    if args.table:
        tab = json.loads(args.table.read_text("utf8"))["rows"]
        if coeff != [v[-1] for v in tab[: args.D + 1]]:
            raise ArithmeticError("independent check failed")
        print("all leading coefficients match through", args.D)
    for i in range(max(1, args.D - 8), args.D + 1):
        print(i, coeff[i])
