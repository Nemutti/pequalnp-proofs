"""Replay the selected source files inside the pinned project's Lake environment."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
GROUPS = {
    "lower103": (".", ["PHP54Compact103"]),
    "weakening": ("weakening", ["TwoWeak107"]),
    "frontier": ("frontier", ["IntermediateParity", "HighParityLimit"]),
    "refinements": ("frontier", [
        "NoThreeSix", "PinNonminimal", "PinNineteenClose", "TenOwnerLimit",
        "TenOwnerCover", "ActualWordSearch", "ThreeByTwoTrace", "SmallTreeRename",
    ]),
}


def build_order(directory, roots):
    ordered = []
    visited = set()

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        source = directory / (name + ".lean")
        contents = source.read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import\s+(\S+)", contents, flags=re.MULTILINE):
            if (directory / (dep + ".lean")).is_file():
                visit(dep)
            elif not dep.startswith(("Mathlib.", "PEqualNP.")) and dep != "Init":
                raise ValueError(f"Missing local dependency {dep} in {source.name}")
        ordered.append(source)

    for name in roots:
        visit(name)
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("--list", action="store_true", help="Check the manifest and print the build order.")
    args = parser.parse_args()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, relative = line.split("  ", 1)
        if hashlib.sha256((ROOT / relative).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch: {relative}")
    folder, roots = GROUPS[args.group]
    directory = ROOT / folder
    sources = build_order(directory, roots)
    if args.list:
        for source in sources:
            print(source.relative_to(ROOT).as_posix())
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if not re.search(r"\bversion 4\.36\.0\b", version):
        raise SystemExit("Expected Lean 4.36.0; start from the pinned checkout's lean directory.")
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Start this script using lake env python3 as shown in README.md.")
    with tempfile.TemporaryDirectory(prefix="pcx178-") as output:
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_PATH"] = output + os.pathsep + env["LEAN_PATH"]
        for source in sources:
            print(f"Checking {source.name}", flush=True)
            subprocess.run(["lean", "-R", str(directory), "-j1", "-DElab.async=false",
                            "-o", str(Path(output) / (source.stem + ".olean")), str(source)],
                           env=env, check=True)


if __name__ == "__main__":
    main()
