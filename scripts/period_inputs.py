"""Input tables for directional cylinder calculations."""

import json
from pathlib import Path
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[1] / "data"
RAW = ROOT / "box41.json"
SHORT = ROOT / "box27.json"


@lru_cache(None)
def read(source):
    return json.loads(Path(source).read_text(encoding="utf8"))


if __name__ == "__main__":
    from box_strips import batch

    build = ROOT.parent / "build"
    build.mkdir(exist_ok=True)
    for path, m, d in [(SHORT, 12, 27), (RAW, 10, 41)]:
        assert batch(m, d, build / path.name, True) == read(path)
        print(path.name, "checked")
