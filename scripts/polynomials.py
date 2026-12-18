"""Polynomial arithmetic in increasing powers and the finite strip table."""

from pathlib import Path
import json


def times(A, B):
    if not A or not B:
        return []
    C = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                C[i + j] += x * y
    return C


def add(A, B, s=1):
    C = list(A) + [0] * max(0, len(B) - len(A))
    for j, y in enumerate(B):
        C[j] += s * y
    return C


def divide(A, n):
    if not all(x % n == 0 for x in A):
        raise ArithmeticError("non-integral coefficient")
    return [x // n for x in A]


def evalpoly(A, x):
    v = 0
    for c in reversed(A):
        v = v * x + c
    return v


def series_table():
    return json.loads(
        (Path(__file__).resolve().parents[1] / "data" / "pressure46.json").read_text(
            encoding="utf8"
        )
    )["rows"]
