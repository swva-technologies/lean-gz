#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Runs the test program under QEMU: the cores against their specifications, on the target.

It also prints how many instructions a core takes, beside the same algorithm in Rust. The
Rust is built twice: as the target asks, which forbids unaligned loads, and with them allowed,
as they are in the core. `docs/MEASUREMENTS.md` explains the numbers.

With `LEAN_GZ_PI_QEMU` set to a QEMU that has the `raspi5b` machine of
https://github.com/swva-technologies/rpi5_machine, it runs on that board too.
"""

import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

from rust_tools import build

UNALIGNED = "-C target-feature=-strict-align"
VIRT = ["qemu-system-aarch64", "-M", "virt", "-cpu", "cortex-a76", "-m", "256M"]
# With `-icount`, the counts of instructions are exact.
OPTIONS = ["-smp", "1", "-icount", "shift=0", "-nodefaults", "-nographic",
           "-semihosting-config", "enable=on,target=native", "-kernel"]
WANTED = ["compiled from Lean: 11010 answers agree", "written in Rust: 11010 answers agree",
          "library copy: 11010 answers agree", "empty blocks",
          "CRC-32, compiled from Lean: 4992 answers agree", "CRC-32, written in Rust: 4992 answers agree",
          "code tables, compiled from Lean: 7372 answers agree",
          "code tables, written in Rust: 7372 answers agree", "CRC-32 of no bytes", "code tables, 1,024 distances", "exit 0"]


def emulate(machine, directory, flags, features=()):
    """What the test program prints on a machine, and its exit code."""
    program = build(directory, "-p", "lean-gz-test", *features, flags=flags) / "lean-gz-test"
    done = subprocess.run([*machine, *OPTIONS, str(program)],
                          capture_output=True, text=True, timeout=300)
    return f"{done.stdout}{done.stderr}exit {done.returncode}\n"


def main():
    runs = [("virt, Rust as the target asks", VIRT, "strict", "", ()),
            ("virt, Rust with unaligned loads", VIRT, "unaligned", UNALIGNED, ())]
    if pi := os.environ.get("LEAN_GZ_PI_QEMU"):
        runs.append(("Raspberry Pi 5, Rust with unaligned loads", [pi, "-M", "raspi5b", "-m", "2G"],
                     "pi", UNALIGNED, ("--features", "raspberry-pi")))
    failed = 0
    with ThreadPoolExecutor(max_workers=3) as pool:
        for (name, *_), said in zip(runs, pool.map(lambda r: emulate(*r[1:]), runs)):
            missing = [text for text in WANTED if text not in said]
            failed += bool(missing)
            print(f"FAILED  {name}: no {missing} in:\n{said}" if missing else f"ok      {name}")
            for line in said.splitlines():
                if "instructions" in line and not missing:
                    print(f"        {line}")
    print(f"cores: {len(runs) - failed} of {len(runs)} runs passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
