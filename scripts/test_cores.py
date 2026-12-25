#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Runs the test program under QEMU: the cores against their specifications, on the target.

It adds streams of real files with changes in them, which it also replays on the host.

It also prints how many instructions a core takes, beside the same algorithm in Rust. The
Rust is built twice: as the target asks, which forbids unaligned loads, and with them allowed,
as they are in the core. `docs/MEASUREMENTS.md` explains the numbers.

With `LEAN_GZ_PI_QEMU` set to a QEMU that has the `raspi5b` machine of
https://github.com/swva-technologies/rpi5_machine, it runs on that board too.
"""

import os
import pathlib
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

from inputs import write, write_real
from rust_tools import ROOT, RUST, build, run

UNALIGNED = "-C target-feature=-strict-align"
VIRT = ["qemu-system-aarch64", "-M", "virt", "-cpu", "cortex-a76", "-m", "256M"]
# With `-icount`, the counts of instructions are exact.
OPTIONS = ["-smp", "1", "-icount", "shift=0", "-nodefaults", "-nographic",
           "-semihosting-config", "enable=on,target=native", "-kernel"]
CHANGED = [f"inflate, changed files, {which}: " for which in ("compiled from Lean", "written in Rust")]
ON_HOST = ["inflate, compiled from Lean: 24145 answers agree", "inflate, written in Rust: 24145 answers agree",
           "CRC-32, compiled from Lean: 4992 answers agree", "CRC-32, written in Rust: 4992 answers agree",
           *CHANGED, "exit 0"]
WANTED = [*ON_HOST, "the same, each after an empty fixed one: ", "CRC-32 of no bytes"]


def prepare(inputs):
    """Writes what the test program reads: streams to measure, and vectors of changed files."""
    write(f"{inputs}/inputs")
    write_real(f"{inputs}/real")
    run(["lake", "-d", "..", "build", "vectors"])
    vectors = run([str(ROOT / ".lake/build/bin/vectors"), "mutated", f"{inputs}/real"])
    pathlib.Path(inputs, "mutated").write_text(vectors)


def host(inputs):
    """What the test program prints on the host, for all but the measurements."""
    done = subprocess.run(["cargo", "run", "--locked", "--quiet", "-p", "lean-gz-test", "--", f"{inputs}/mutated"],
                          cwd=RUST, capture_output=True, text=True)
    return f"{done.stdout}{done.stderr}exit {done.returncode}\n"


def emulate(inputs, machine, directory, flags, features=()):
    """What the test program prints on a machine, and its exit code. It reads its inputs from the
    directory that it runs in."""
    program = build(directory, "-p", "lean-gz-test", *features, flags=flags) / "lean-gz-test"
    done = subprocess.run([*machine, *OPTIONS, str(program)],
                          capture_output=True, text=True, timeout=300, cwd=inputs)
    return f"{done.stdout}{done.stderr}exit {done.returncode}\n"


def main():
    runs = [("virt, Rust as the target asks", VIRT, "strict", "", ()),
            ("virt, Rust with unaligned loads", VIRT, "unaligned", UNALIGNED, ())]
    if pi := os.environ.get("LEAN_GZ_PI_QEMU"):
        runs.append(("Raspberry Pi 5, Rust with unaligned loads", [pi, "-M", "raspi5b", "-m", "2G"],
                     "pi", UNALIGNED, ("--features", "raspberry-pi")))
    failed = 0
    with tempfile.TemporaryDirectory() as inputs, ThreadPoolExecutor(max_workers=4) as pool:
        prepare(inputs)
        names = ["host", *(name for name, *_ in runs)]
        results = pool.map(lambda r: emulate(inputs, *r[1:]) if r else host(inputs), [None, *runs])
        for name, said in zip(names, results):
            missing = [text for text in (WANTED if name != "host" else ON_HOST) if text not in said]
            failed += bool(missing)
            print(f"FAILED  {name}: no {missing} in:\n{said}" if missing else f"ok      {name}")
            for line in said.splitlines():
                if ("instructions" in line or "changed" in line) and not missing:
                    print(f"        {line}")
    print(f"cores: {len(names) - failed} of {len(names)} runs passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
