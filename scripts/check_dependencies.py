#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""No code from outside: reads Lake's manifest and `lakefile.toml`."""

import json
import pathlib
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def problems():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        yield f"Lean package {package['name']} comes from outside this repository"
    for required in tomllib.loads((ROOT / "lakefile.toml").read_text()).get("require", []):
        yield f"lakefile.toml requires {required.get('name')}"
    # There are no crates yet. The change that adds the first one teaches this gate to read
    # `cargo metadata`; until then it refuses what it cannot check.
    listed = subprocess.run(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "*Cargo.toml", "*Cargo.lock"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout
    for name in listed.splitlines():
        yield f"{name}: this gate cannot read crates yet"


def main():
    found = list(problems())
    for problem in found:
        print(problem, file=sys.stderr)
    print(f"dependencies: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
