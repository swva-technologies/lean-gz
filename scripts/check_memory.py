#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Holds each trusted C text to the instructions that it must be on the target.

`lean/LeanGzAudit/Alone.lean` makes a function of each C text in `LeanGz`, and Lean writes their C. This compiles
that twice and reads the machine code:

* **Optimized, as a core is,** a function is the instructions listed here and nothing else.
* **Not optimized,** it makes no access outside its stack but the one listed, of the same width. The optimizer
  assumes that a text never reads past a variable, so a text that does can look right in the first form.

What a register holds follows from the order of the parameters. A person still has to compare this list with the
Lean definitions in `lean/LeanGz/Memory/Impl.lean`.
"""

import re
import sys
import tempfile

from rust_tools import ROOT, run

MADE = ROOT / ".lake/build/ir/LeanGzAudit/Alone.c"

# For each C text, its instructions. The first arguments are the three sizes, in x0 to x2, and then the memory, in
# x3, but for `inputPart`, which has one size and no memory. A text that gives the memory back moves it to x0.
MEMORY_BACK = "mov x0, x3"
EXPECTED = {
    # Loads. The region's address is in x4 and the place in x5, or the place in x4 for the work area.
    "Mem_inputByte": ["ldrb w0, [x4, x5]"],
    "Mem_outputByte": ["ldrb w0, [x4, x5]"],
    "Mem_inputWord": ["ldr x0, [x4, x5]"],
    "Mem_outputWord": ["ldr x0, [x4, x5]"],
    "Mem_workWord": ["ldr x0, [x3, x4, lsl #3]"],
    # Stores. What is stored comes after the place.
    "Mem_putByte": [MEMORY_BACK, "strb w6, [x4, x5]"],
    "Mem_putHalf": [MEMORY_BACK, "str w6, [x4, x5]"],
    "Mem_putWord": [MEMORY_BACK, "str x6, [x4, x5]"],
    "Mem_setWork": [MEMORY_BACK, "str x5, [x3, x4, lsl #3]"],
    # What only the model sees.
    "Mem_noteInput": [MEMORY_BACK],
    "Mem_noteOutput": [MEMORY_BACK],
    "Mem_noteWork": [MEMORY_BACK],
    "Mem_tick": [MEMORY_BACK],
    "Mem_after": ["mov x0, x5"],
    "Reply_after": ["mov x0, x4"],
    # A word in place of an address, and back.
    "Mem_reply": ["mov x0, x4"],
    "Mem_word": [MEMORY_BACK],
    # Lending: an address with an offset, and the lender's memory at the end.
    "Mem_lend": ["add x0, x3, x4, lsl #3"],
    "Mem_inputPart": ["add x0, x1, x2"],
    "Mem_outputPart": ["add x0, x4, x5"],
    "Mem_backInput": ["mov x0, x6"],
    "Mem_backOutput": ["mov x0, x5"],
}

# What Lean calls a function of `Alone.lean`, wherever the text that it stands for is declared.
PREFIX = "lp_LeanGz_LeanGzAudit_Alone_"
FUNCTION = re.compile(r"^[0-9a-f]+ <(.+)>:$")
INSTRUCTION = re.compile(r"^\s+[0-9a-f]+:\s+(\S+)\s*(.*?)\s*(?://.*)?$")
ACCESS = re.compile(r"^(ldr|ldur|ldrb|ldurb|str|stur|strb|sturb) ([wx])\d+, \[(\w+)")
# What code that is not optimized does besides: it computes, and jumps to its next line.
NO_ACCESS = {"add", "sub", "mov", "b", "ret"}


def compiled(tools, level, directory):
    """The instructions of each function that stands for a C text. Lean may make one of them twice, the second
    time without the arguments that do not run."""
    built = f"{directory}/alone{level}.o"
    # As `rust/core-build/core.rs` compiles a core, but for the tuning, which orders instructions.
    run([f"{tools}/bin/clang", "--target=aarch64-unknown-none", "-mgeneral-regs-only", "-munaligned-access",
         "-std=c11", level, "-ffreestanding", "-nostdinc", "-isystem", f"{tools}/include/clang",
         "-isystem", f"{tools}/include", "-c", str(MADE), "-o", built])
    host = re.search(r"^host: (\S+)$", run(["rustc", "-vV"]), re.M)[1]
    disassembler = f"{run(['rustc', '--print', 'sysroot']).strip()}/lib/rustlib/{host}/bin/llvm-objdump"
    found, code = {}, None
    for line in run([disassembler, "-d", "--no-show-raw-insn", built]).splitlines():
        if start := FUNCTION.match(line):
            name = start[1]
            code = None
            # Not the functions for boxed values, which no core uses, nor the module's initializer.
            if name.startswith(PREFIX) and not name.endswith("___boxed"):
                code = found.setdefault(name, [])
        elif code is not None and (instruction := INSTRUCTION.match(line)):
            code.append(f"{instruction[1]} {instruction[2]}".strip())
    return found


def outside_stack(code):
    """The accesses of some code to memory that is not its stack, as an instruction and a width."""
    for instruction in code:
        access = ACCESS.match(instruction)
        if access:
            if access[3] != "sp":
                yield access[1].replace("ur", "r"), access[2]
        elif instruction.split()[0] not in NO_ACCESS:
            yield instruction, "is not known to this check"


def problems(tools, directory):
    """What is wrong, a line for each."""
    seen = set()
    for level in ("-O2", "-O0"):
        for symbol, code in compiled(tools, level, directory).items():
            name = symbol.removeprefix(PREFIX).removeprefix("LeanGz_Core_").removesuffix("___redArg")
            seen.add(name)
            wanted = EXPECTED.get(name)
            if wanted is None:
                yield f"{name}: a C text that is not on the list"
            elif level == "-O2" and code != [*wanted, "ret"]:
                yield f"{name}: compiles to {code}, and not to {wanted}"
            elif level == "-O0":
                accesses, due = list(outside_stack(code)), list(outside_stack(wanted))
                if accesses != due:
                    yield f"{name}: not optimized, reaches memory by {accesses}, and not by {due}"
    for name in sorted(EXPECTED.keys() - seen):
        yield f"{name}: on the list, but there is no such C text"


def main():
    run(["lake", "-d", str(ROOT), "build", "LeanGzAudit.Alone:c"])
    tools = run(["lake", "-d", str(ROOT), "env", "lean", "--print-prefix"]).strip()
    with tempfile.TemporaryDirectory() as directory:
        wrong = sorted(set(problems(tools, directory)))
    for line in wrong:
        print(line, file=sys.stderr)
    print(f"C texts: {len(EXPECTED)} on the list, {len(wrong)} problems")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
