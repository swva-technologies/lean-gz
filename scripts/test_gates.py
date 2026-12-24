#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Breaks what each gate checks, in a copy of the tree, and expects the gate to fail."""

import pathlib
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
HYGIENE = [sys.executable, "scripts/hygiene.py", "."]
DEPENDENCIES = [sys.executable, "scripts/check_dependencies.py"]
LEAN = ["lake", "build", "LeanGzAudit"]
# As `check.sh` runs it, since a cached build does not see a file nothing imports.
AUDIT = ["lake", "env", "lean", "lean/LeanGzAudit/Audit.lean"]
COMPARE = ["sh", "-c", 'lake build answers && exec "$0" scripts/compare_zlib.py', sys.executable]
PROMISES = "lean/LeanGz/Promises.lean"
KEPT = "lean/LeanGzAudit/Kept.lean"
CONSISTENT = "lean/LeanGzAudit/Consistent.lean"
INFLATE = "lean/LeanGz/Spec/Inflate.lean"
GZIP = "lean/LeanGz/Spec/Gzip.lean"
PLANTED = "lean/LeanGz/Spec/Planted.lean"
HEADER = "-- SPDX-License-Identifier: MIT\n"
DOC = "/-- Planted. -/\n"


def append(name, text):
    return lambda tree: (tree / name).write_text((tree / name).read_text() + text)


def replace(name, old, new):
    def change(tree):
        text = (tree / name).read_text()
        assert old in text, f"{name} no longer holds {old!r}"
        (tree / name).write_text(text.replace(old, new, 1))
    return change


def plant_spec(text, imported=True):
    def change(tree):
        (tree / PLANTED).write_text(HEADER + text)
        if imported:
            replace("lean/LeanGz.lean", "import ", "import LeanGz.Spec.Planted\nimport ")(tree)
    return change


# What is planted, how, the gate, and what the gate must say.
CASES = [
    ("a session link", append("README.md", "claude.ai/code/" + "session_0123\n"), HYGIENE, "private session"),
    ("no license header", replace("SECURITY.md", "SPDX", "XXXX"), HYGIENE, "SECURITY.md: no `SPDX"),
    ("a trailing space", append("README.md", "x \n"), HYGIENE, "trailing space"),
    ("another version", replace("lakefile.toml", 'version = "', 'version = "9'), HYGIENE, "states version"),
    ("a Lean package", replace("lake-manifest.json", '"packages": []', '"packages": [{"name": "planted"}]'),
     DEPENDENCIES, "Lean package planted"),
    ("a required package", append("lakefile.toml", '[[require]]\nname = "planted"\n'),
     DEPENDENCIES, "requires planted"),
    ("a crate the gate cannot read", lambda tree: (tree / "Cargo.toml").write_text(""),
     DEPENDENCIES, "cannot read crates"),
    ("an axiom", append(KEPT, DOC + "axiom planted : False\n"), LEAN, "is an axiom declaration"),
    ("an axiom under the consistency proofs", append(CONSISTENT, DOC + "axiom planted : False\n"),
     LEAN, "is an axiom declaration"),
    ("a sorry", append(KEPT, DOC + "theorem planted : 1 = 2 := sorry\n"), LEAN, "sorry"),
    ("native_decide", append(KEPT, DOC + "theorem planted : 2 = 2 := by native_decide\n"), LEAN, "depends on"),
    ("a promise that is assumed",
     append(KEPT, DOC + "theorem planted (h : LeanGz.Codes.Promise) : LeanGz.Codes.Promise := h\n"),
     LEAN, "concludes a promise from an assumption"),
    ("a promise kept by a stand-in",
     lambda tree: (replace(KEPT, "import LeanGz\n", "import LeanGz\nimport LeanGzAudit.Consistent\n")(tree),
                   append(KEPT, DOC + "theorem planted : LeanGz.Inflate.Promise (LeanGzAudit.standIn LeanGz.inflate) :=\n"
                          "  LeanGzAudit.standIn_keeps _ _ LeanGz.inflate_size\n")(tree)),
     LEAN, "is not about a running core"),
    ("an outside import", plant_spec("import Lean\n"), LEAN, "is reachable from LeanGz"),
    ("a file nothing imports", plant_spec("", imported=False), AUDIT, "is not imported from"),
    ("a specification that rests on a proof", plant_spec("import LeanGz.Theorems.Capacity\n"),
     LEAN, "from a layer it may not"),
    ("no docstring", append(PROMISES, "def LeanGz.planted : Nat := 0\n"), LEAN, "missing doc"),
    ("a wrong polynomial", replace("lean/LeanGz/Spec/Crc32.lean", "0xedb88320", "0xedb88321"), LEAN, "crc32"),
    ("a wrong distance", replace(INFLATE, "(1537, 9)", "(1536, 9)"), COMPARE, "UNEXPLAINED"),
    ("a wrong order of lengths", replace(INFLATE, "14, 1, 15]", "14, 15, 1]"), COMPARE, "UNEXPLAINED"),
    ("incomplete codes let through", replace(INFLATE, "Complete literals ∧", "used literals ≤ 2 ^ longestWord ∧"),
     COMPARE, "UNEXPLAINED"),
    ("287 literal codes let through", replace(INFLATE, "≤ 286 then", "≤ 288 then"), COMPARE, "UNEXPLAINED"),
    ("a reserved flag let through", replace(GZIP, "32 ≤ flags", "64 ≤ flags"), COMPARE, "UNEXPLAINED"),
]


def run(case):
    """What the gate missed, or `None` if it caught the fault."""
    _, change, gate, expected = case
    with tempfile.TemporaryDirectory() as directory:
        tree = pathlib.Path(directory) / "tree"
        shutil.copytree(ROOT, tree, ignore=shutil.ignore_patterns(".git", "__pycache__"))
        subprocess.run(["git", "init", "-q"], cwd=tree, check=True)
        change(tree)
        done = subprocess.run(gate, cwd=tree, capture_output=True, text=True)
    said = done.stdout + done.stderr
    if done.returncode != 0 and expected in said:
        return None
    return f"exit {done.returncode}, expected {expected!r} in:\n{said[-2000:]}"


def main():
    failed = 0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for case, missed in zip(CASES, pool.map(run, CASES)):
            failed += missed is not None
            print(f"MISSED  {case[0]}: {missed}" if missed else f"ok      {case[0]}")
    print(f"gates: {len(CASES) - failed} of {len(CASES)} planted faults caught")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
