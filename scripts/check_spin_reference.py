"""Compare the reconstructed series with an optional local reference PDF."""

import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from spin_physical import read, isotropic
from test_spin_physical import coupling, digest


def reference(path, page):
    raw = subprocess.check_output(
        [
            "pdftotext",
            "-enc",
            "UTF-8",
            "-layout",
            "-f",
            str(page),
            "-l",
            str(page),
            str(path),
            "-",
        ]
    ).decode("utf-8")
    body = raw.split("(β; 1/2) =", 1)[1].split(". . .", 1)[0].strip().replace("−", "-")
    if body[0].isdigit():
        body = "+" + body
    # Higher exponents may be separate text runs. Use printed order.
    terms = re.findall(r"([+-])\s*(\d+(?:/\d+)?)\s*(?=β|[+-])", body)
    return [Fraction(sign + number) for sign, number in terms]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "pdf", type=Path, help="Butera and Comi, arXiv hep-lat/0204007v1"
    )
    pdf = parser.parse_args().pdf
    print("PDF SHA-256", sha256(pdf.read_bytes()).hexdigest())
    for j, page in ((1, 7), (2, 16)):
        ref = reference(pdf, page)
        assert len(ref) == 28 - 2 * j, (page, len(ref))
        actual = coupling(isotropic(read(), 12, j))
        for i, v in enumerate(ref):
            assert v == actual[i], (j, i, v, actual[i])
        print("response", 2 * j, "matched", len(ref), "normalized SHA-256", digest(ref))
