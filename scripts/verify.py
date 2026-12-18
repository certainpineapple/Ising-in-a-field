"""Run the supplied exact checks. --strips regenerates the integer input tables."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(name, *options):
    print("Checking", name, flush=True)
    subprocess.run([sys.executable, "-B", "-X", "utf8", str(ROOT / "scripts" / name),
                    *map(str, options)], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strips", choices=("36", "46", "both"))
    args = parser.parse_args()
    if args.strips:
        with tempfile.TemporaryDirectory() as temp:
            for s, degree in ((17, 36), (22, 46)):
                if args.strips in (str(degree), "both"):
                    run("strip_shanks.py", s, Path(temp) / f"pressure{degree}.json",
                        "--through", degree, "--compare", ROOT / "data" / "pressure46.json")
    for name in ("torus.py", "complex_field_check.py", "check_mixed.py",
                 "check_matrices.py", "check_chains.py"):
        run(name)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
