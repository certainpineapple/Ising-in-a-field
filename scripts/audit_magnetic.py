"""Check the leading magnetic coefficients by rectangle enumeration.
Input --chan (optional) is a local copy of Chan's published series file.
No network access is required. The hard-square computation only uses open boxes.
"""

from math import comb
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json
from hard_square_check import leading_y
from magnetic_table import verify, DIFFERENCES

CHAN_HASH = "58803b7b4c3ab37c010c427488591d10b999dcd1e8dbd682b85888f88a1ee8f1"
APPENDIX = {
    27: -518387340284430020982,
    28: -3590108432622951335298,
    29: 24916720841121272335455,
}


def exp_top(h):
    e = [1]
    for d in range(1, len(h)):
        c, r = divmod(sum(h[j] * e[d - j] for j in range(1, d + 1)), d)
        if r:
            raise ArithmeticError("expected integer partition coefficient")
        e.append(c)
    return e


def magnetic_top(e):
    return {
        k: (-1) ** (k // 2 + 1)
        * sum(comb(k - 1, d - 2) * e[d] for d in range(2, k + 2))
        for k in range(1, len(e) - 1)
    }


def independent(D=30, chan=None, table=None):
    h = leading_y(D)
    e = exp_top(h)
    lc = magnetic_top(e)
    if chan is not None:
        if sha256(chan).hexdigest() != CHAN_HASH:
            raise ArithmeticError("unexpected series file")
        external = list(map(int, chan.split()))
        if external[: D + 1] != e:
            raise ArithmeticError("hard-square external series mismatch")
    for k, old in APPENDIX.items():
        if k in lc:
            r, s, t = DIFFERENCES[k]
            if lc[k] - old != (-1) ** s * t[-1] or lc[k] == old:
                raise ArithmeticError(("leading discrepancy", k))
    if table is not None:
        marked = json.loads(Path(table).read_text("utf8"))["rows"][: D + 1]
        P = verify(marked)
        if h != [row[-1] for row in marked]:
            raise ArithmeticError("temperature leading terms disagree")
        if lc != {i: v[0] for i, v in P.items()}:
            raise ArithmeticError("M leading terms disagree")
    return lc


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--D", type=int, default=30)
    p.add_argument("--chan", type=Path)
    p.add_argument("--table", type=Path)
    args = p.parse_args()
    lc = independent(args.D, args.chan.read_bytes() if args.chan else None, args.table)
    print("verified through k =", max(lc))
    for k, original in APPENDIX.items():
        if k in lc:
            print(
                k, "computed", lc[k], "published", original, "delta", lc[k] - original
            )
