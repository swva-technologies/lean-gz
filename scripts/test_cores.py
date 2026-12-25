#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Runs the test program under QEMU: the cores against their specifications, on the target.

It adds streams and members of real files with changes in them, which it also replays on the host. There
a real arm64 `Image.gz`, which `kernel.py` fetches, must unpack to what zlib and gzip make of it.

It also prints how many instructions a core takes, beside the same algorithm in Rust. The
Rust is built twice: as the target asks, which forbids unaligned loads, and with them allowed,
as they are in the core. `docs/MEASUREMENTS.md` explains the numbers.

Beside the second one, the core must keep to the maintainer's budget on the real kernel (decision D16).

With `LEAN_GZ_PI_QEMU` set to a QEMU that has the `raspi5b` machine of
https://github.com/swva-technologies/rpi5_machine, it runs on that board too.
"""

import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import kernel
from inputs import real_kernel, write, write_real
from rust_tools import ROOT, RUST, build, run

UNALIGNED = "-C target-feature=-strict-align"
VIRT = ["qemu-system-aarch64", "-M", "virt", "-cpu", "cortex-a76", "-m", "256M"]
# With `-icount`, the counts of instructions are exact.
OPTIONS = ["-smp", "1", "-icount", "shift=0", "-nodefaults", "-nographic",
           "-semihosting-config", "enable=on,target=native", "-kernel"]
WHICH = ("compiled from Lean", "written in Rust")
SAME = [*(f"{core}, {which}: {count} answers agree" for core, count in
          (("inflate", 24145), ("gzip", 22605), ("CRC-32", 4992)) for which in WHICH),
        *(f"{core}, changed files, {which}: " for core in ("inflate", "gzip") for which in WHICH), "exit 0"]
ON_HOST = [*SAME, f"a real file, at most {2**64 - 1} bytes a call: right", "a real file, at most 65536 bytes a call: right"]
WANTED = [*SAME, "an arm64 kernel, Image.gz: ", "the same, each after an empty fixed one: ", "CRC-32 of no bytes"]

# The most instructions a core may take on a real kernel, in hundredths of what the direct Rust version
# takes with unaligned loads. Only the maintainer changes it.
BUDGET = 125
ON_BUDGET = ("an arm64 kernel, Image.gz", "the same, 65,536 bytes a call", "an arm64 kernel, its DEFLATE stream")
COUNTS = re.compile(r"^(.+): \d+ bytes in, \d+ out; instructions (\d+) compiled from Lean, (\d+) written in Rust; ", re.M)


def off_budget(said):
    """What is wrong with the counts for the real kernel. A count that is not there is wrong too."""
    counts = COUNTS.findall(said)
    for wanted in ON_BUDGET:
        found = [(int(lean), int(rust)) for name, lean, rust in counts if name == wanted]
        if len(found) != 1:
            yield f"{wanted}: {len(found)} counts, and not one"
        for lean, rust in found:
            if lean * 100 > rust * BUDGET:
                yield (f"{wanted}: {lean / rust:.2f} times the instructions of the Rust version, "
                       f"and the budget is {BUDGET / 100}")


def prepare(inputs):
    """Writes what the test program reads: inputs to measure, vectors of changed files, and a kernel."""
    here = pathlib.Path(inputs)
    write(here / "inputs")
    write_real(here / "inflate-real", here / "gzip-real")
    (here / "Image").write_bytes(real_kernel()[2])
    run(["lake", "-d", "..", "build", "vectors"])

    def change(core):
        vectors = run([str(ROOT / ".lake/build/bin/vectors"), "mutated", core, str(here / f"{core}-real")])
        (here / f"{core}-changed").write_text(vectors)
    with ThreadPoolExecutor() as pool:
        list(pool.map(change, ("inflate", "gzip")))


def host(inputs):
    """What the test program prints on the host, for all but the measurements."""
    files = [f"{inputs}/inflate-changed", f"{inputs}/gzip-changed", str(kernel.KEPT), f"{inputs}/Image"]
    done = subprocess.run(["cargo", "run", "--locked", "--quiet", "--release", "-p", "lean-gz-test", "--", *files],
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
        for (name, said), flags in zip(zip(names, results), [None, *(r[3] for r in runs)]):
            missing = [text for text in (WANTED if name != "host" else ON_HOST) if text not in said]
            over = list(off_budget(said)) if flags == UNALIGNED and not missing else []
            failed += bool(missing or over)
            print(f"FAILED  {name}: no {missing} in:\n{said}" if missing else
                  f"{'FAILED' if over else 'ok    '}  {name}")
            for line in over:
                print(f"        over budget: {line}")
            for line in said.splitlines():
                if ("instructions" in line or "changed" in line or "a real file" in line) and not missing:
                    print(f"        {line}")
    print(f"cores: {len(names) - failed} of {len(names)} runs passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
