"""Check the lattice examples and carpet certificates outside the source tree.

Use --full to repeat the two largest periodic computations.  With --build,
also search for a positive witness with NumPy before checking it over Z.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions for the checks.")
    with tempfile.TemporaryDirectory(prefix="ising-carpets-") as tmp:
        work = Path(tmp) / "carpets"
        ignore = shutil.ignore_patterns("__pycache__", "*.pyc")
        shutil.copytree(ROOT / "scripts" / "carpets", work, ignore=ignore)
        shutil.copytree(ROOT / "data" / "carpets", work / "data")
        shutil.copyfile(ROOT / "data" / "pressure46.json", work / "hypercubic" / "pressure46.json")
        shutil.copyfile(work / "data" / "lattice.json", work / "hypercubic" / "results.json")
        subprocess.run([sys.executable, "-B", "-X", "utf8", "reproduce.py", *sys.argv[1:]],
                       cwd=work, check=True)


if __name__ == "__main__":
    main()
