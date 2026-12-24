# SPDX-License-Identifier: MIT
"""What the Rust gates and tests share: where things are and how to run them."""

import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RUST = ROOT / "rust"
TARGET = "aarch64-unknown-none-softfloat"


def run(command, **options):
    """What a command printed. Ends the program if the command fails."""
    done = subprocess.run(command, cwd=RUST, capture_output=True, text=True, **options)
    if done.returncode != 0:
        sys.exit(f"{command[0]} failed:\n{done.stdout}{done.stderr}")
    return done.stdout


def build(directory, *arguments, flags=""):
    """Builds for the target in a directory of its own, and says where the programs are."""
    run(["cargo", "build", "--locked", "--release", "--target", TARGET,
         "--target-dir", f"target/{directory}", *arguments],
        env={**os.environ, "RUSTFLAGS": flags})
    return RUST / "target" / directory / TARGET / "release"
