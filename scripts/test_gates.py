#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Breaks what each gate checks, in a copy of the tree, and expects the gate to fail.

With words after it, it tries only the faults whose names hold one of them.
"""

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
EXAMPLES = ["lake", "build", "LeanGzAudit.Examples"]
LAYOUT = ["lake", "build", "LeanGzAudit.Layout"]
COMPILED = ["lake", "build", "LeanGzAudit.Compiled"]
UNSAFE = [sys.executable, "scripts/check_unsafe.py"]
C_TEXTS = [sys.executable, "scripts/check_memory.py"]
KERNEL = [sys.executable, "scripts/kernel.py"]
CORES = [sys.executable, "scripts/test_cores.py"]
CARGO = ["cargo", "--config", "term.quiet=true"]
FACE = [*CARGO, "build", "--manifest-path", "rust/Cargo.toml", "-p", "lean-gz-inflate"]
FACE_CRC32 = [*FACE[:-1], "lean-gz-crc32"]
FACE_GZIP = [*FACE[:-1], "lean-gz"]
REPLAY = [*CARGO, "run", "--manifest-path", "rust/Cargo.toml", "-p", "lean-gz-test"]
COMPARE = ["sh", "-c", 'lake build answers && exec "$0" scripts/compare_zlib.py', sys.executable]
KEPT = "lean/LeanGzAudit/Kept.lean"
CONSISTENT = "lean/LeanGzAudit/Consistent.lean"
INFLATE = "lean/LeanGz/Inflate/Spec.lean"
GZIP = "lean/LeanGz/Gzip/Spec.lean"
DECODER = "lean/LeanGz/Decoder/Spec.lean"
MEMORY = "lean/LeanGz/Memory/Impl.lean"
CORE = "lean/LeanGz/Inflate/Impl.lean"
COPY = "lean/LeanGz/Copy/Impl.lean"
CRC32 = "lean/LeanGz/Crc32/Impl.lean"
GZIP_CORE = "lean/LeanGz/Gzip/Impl.lean"
CODES = "lean/LeanGz/Codes/Impl.lean"
FACE_CODE = "rust/lean-gz-inflate/src/lib.rs"
GZIP_CODE = "rust/lean-gz/src/lib.rs"
CRC32_CALLS = "rust/lean-gz-crc32/build.rs"
VECTORS = "lean/Vectors.lean"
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


def plant_module(name, text, imported=True):
    """Adds a module of a unit of its own, `LeanGz.Planted`, and has the library import it."""
    def change(tree):
        file = tree / "lean/LeanGz/Planted" / (name.replace(".", "/") + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(HEADER + text)
        if imported:
            replace("lean/LeanGz.lean", "import ", f"import LeanGz.Planted.{name}\nimport ")(tree)
    return change


def plant_core(text, signature="uint64_t(uint64_t)"):
    """Adds an exported function to the smallest core, and to the calls its Rust face links."""
    def change(tree):
        append(CRC32, "namespace LeanGz.Core\n" + text + "end LeanGz.Core\n")(tree)
        call = f'("lean_gz_planted", "(x: u64) -> u64", "{signature}"),'
        replace(CRC32_CALLS, "calls: &[", "calls: &[" + call)(tree)
    return change


def plant_crate(user, path, name, workspace):
    """Makes a crate and lets another use it, and updates the lock file as its author would."""
    def change(tree):
        (tree / "rust" / path / "src").mkdir(parents=True)
        (tree / "rust" / path / "src/lib.rs").write_text("")
        (tree / "rust" / path / "Cargo.toml").write_text(f'[package]\nname = "{name}"\n{workspace}')
        append(f"rust/{user}/Cargo.toml", f'\n[dependencies.{name}]\npath = "../{path}"\n')(tree)
        subprocess.run(["cargo", "metadata", "--offline", "--format-version", "1"],
                       cwd=tree / "rust", check=True, capture_output=True)
    return change


def slower(rounds):
    """Makes the first call for an input go round so many times more for each byte of it, and do nothing."""
    return replace(GZIP_CODE, "None => 1,", "None => {\n                for i in 0..self.input.len().wrapping_mul("
                   f"{rounds}) {{\n                    core::hint::black_box(i);\n                }}\n                1\n            }}")


THEOREM = DOC + "theorem planted : True := trivial\n"
EXPORT = DOC + "@[export lean_gz_planted] "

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
    ("a crate from outside", plant_crate("lean-gz-inflate", "../planted", "planted", "[workspace]\n"),
     DEPENDENCIES, "crate planted comes from outside"),
    ("a crate used where it may not be",
     lambda tree: (replace("rust/Cargo.toml", '"lean-gz-inflate", ', '"lean-gz-inflate", "lean-gz-other", ')(tree),
                   plant_crate("lean-gz-inflate", "lean-gz-other", "lean-gz-other", "")(tree)),
     DEPENDENCIES, "crate lean-gz-inflate may not use lean-gz-other"),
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
    ("an outside import", plant_module("Spec", "import Lean\n" + THEOREM), LEAN, "is reachable from LeanGz"),
    ("a file nothing imports", plant_module("Spec", THEOREM, imported=False), AUDIT, "is not imported from"),
    ("a specification that rests on code", plant_module("Spec", "import LeanGz.Memory.Impl\n" + THEOREM),
     LAYOUT, "LeanGz.Planted.Spec may not import LeanGz.Memory.Impl"),
    ("a refinement that rests on more than it needs",
     plant_module("Refinement", "import LeanGz.Bits.Theorems\n" + THEOREM),
     LAYOUT, "LeanGz.Planted.Refinement may not import LeanGz.Bits.Theorems"),
    ("a module outside the layout", plant_module("Notes", THEOREM), LAYOUT, "LeanGz.Planted.Notes is outside the layout"),
    ("an empty file", plant_module("Spec", ""), LAYOUT, "LeanGz.Planted.Spec is empty"),
    ("a file with parts and a theorem of its own",
     lambda tree: (plant_module("Refinement.Part", THEOREM)(tree),
                   plant_module("Refinement", "import LeanGz.Planted.Refinement.Part\n" + THEOREM.replace("planted", "too"))(tree)),
     LAYOUT, "has parts, so it may only import"),
    ("a part that its file does not import",
     lambda tree: (plant_module("Refinement.Part", THEOREM)(tree), plant_module("Refinement", "")(tree)),
     LAYOUT, "does not import its part"),
    ("a specification that runs", append(DECODER, DOC + "def LeanGz.planted (n : Nat) : Nat := n * n + 1\n"),
     COMPILED, "LeanGz.planted has code, but LeanGz.Decoder.Spec is no `Impl` file"),
    ("a specification that is C",
     append(DECODER, DOC + '@[extern c inline "#1"]\ndef LeanGz.planted (s : String) : String := s\n'),
     COMPILED, "LeanGz.planted has code, but LeanGz.Decoder.Spec is no `Impl` file"),
    ("a proof that runs", append("lean/LeanGz/Bits/Refinement.lean", DOC + "def LeanGz.planted (n : Nat) : Nat := n * n + 1\n"),
     COMPILED, "LeanGz.planted has code, but LeanGz.Bits.Refinement is no `Impl` file"),
    ("no docstring", append(GZIP, "def LeanGz.planted : Nat := 0\n"), LEAN, "missing doc"),
    ("a wrong polynomial", replace("lean/LeanGz/Crc32/Spec.lean", "0xedb88320", "0xedb88321"),
     EXAMPLES, "Examples.lean"),
    ("a wrong distance", replace(INFLATE, "(1537, 9)", "(1536, 9)"), COMPARE, "UNEXPLAINED"),
    ("a wrong order of lengths", replace(INFLATE, "14, 1, 15]", "14, 15, 1]"), COMPARE, "UNEXPLAINED"),
    ("incomplete codes let through", replace(INFLATE, "Complete literals ∧", "used literals ≤ 2 ^ longestWord ∧"),
     COMPARE, "UNEXPLAINED"),
    ("a core that recurses by itself",
     append(CRC32, EXPORT + "def planted (x : UInt64) : UInt64 :=\n"
            "  if h : x = 0 then 0 else planted (x / 2) + 1\ntermination_by x.toNat\ndecreasing_by\n"
            "  have : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)\n"
            "  simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]\n  omega\n"),
     COMPILED, "recurses, but not by a shared loop"),
    ("a core that allocates",
     plant_core(EXPORT + "def planted (x : UInt64) : List UInt64 := [x]\n", "lean_object *(uint64_t)"),
     FACE_CRC32, "does not stand alone"),
    ("a core with a constant",
     plant_core(DOC + "def table : UInt64 := (List.range 9).foldl (fun a b => a * 3 + b.toUInt64) 1\n" +
                EXPORT + "def planted (x : UInt64) : UInt64 := x + table\n"),
     FACE_CRC32, "writable data"),
    ("a call of another type",
     replace(CRC32_CALLS, "\"uint64_t(uint64_t, uint64_t", "\"uint64_t(uint64_t, uint32_t"), FACE_CRC32,
     "lean_gz_crc32_update is not"),
    ("a copy that goes too far", replace(COPY, "copyWords t out (count >>> 3)", "copyWords t out (count >>> 2)"),
     FACE, "omega could not"),
    ("a core with a wrong polynomial", replace(CRC32, "0xedb88320", "0xedb88321"),
     FACE_CRC32, "Crc32/Refinement.lean"),
    ("a word that moves to a wrong place", replace(CRC32, "(v <<< 44)", "(v <<< 45)"),
     FACE_CRC32, "Crc32/Refinement.lean"),
    ("words moved past the end of the input", replace(CRC32, "(n - 40) >>> 5", "(n + 40) >>> 5"),
     FACE_CRC32, "Crc32/Impl.lean"),
    ("a checksum given back wrongly", replace(MEMORY, '"#5"', '"(#5 + 1)"'),
     REPLAY, "CRC-32, compiled from Lean: after 0 answers, one differs"),
    ("a limit of code words one too high", replace(CODES, "((value + k) <<<", "((value + k + 1) <<<"),
     FACE, "Codes/Refinement/Build.lean"),
    ("an incomplete code let through by the core", replace(CODES, "if total ≤ 1 then 2", "if total ≤ 2 then 2"),
     FACE, "Codes/Refinement/Build.lean"),
    ("a lookup of more bits than the table has", replace(CORE, "Codes.read 2047", "Codes.read 4095"),
     FACE, "Inflate/Impl.lean"),
    ("a match from before the output",
     replace(CORE, "if hd : 1 ≤ distance ∧ distance ≤ o then", "if hd : 1 ≤ distance ∧ distance ≤ o + 1 then"),
     FACE, "Inflate/Impl.lean"),
    ("tables of the fixed codes built for each block", replace(CORE, "if fixed = 1 then", "if fixed = 2 then"),
     FACE, "Inflate/Refinement/Blocks.lean"),
    ("a wrong length for a symbol", replace(CORE, "else 4128", "else 4112"), FACE, "Inflate/Refinement/Rounds.lean"),
    ("a work area one word too far",
     replace(FACE_CODE, "self.work.as_mut_ptr(),", "self.work.as_mut_ptr().wrapping_add(1),"),
     REPLAY, "inflate, compiled from Lean: after 0 answers, one differs"),
    ("a core that reads memory while it is lent",
     append(GZIP_CORE, "namespace LeanGz.Core\n" + EXPORT + "def planted (n c : UInt64) (t : Input n) (m : Mem n c 2) : Mem n c 2 :=\n"
            "  let m := m.noteWork 0 (by decide)\n"
            "  m.askInput t 0 0 (Nat.zero_le _) (fun _ lent => lent.reply (m.workWord 0 (Mem.head_noteWork ..)))\n"
            "    fun v m => m.setWork 0 v (by decide)\nend LeanGz.Core\n"),
     COMPILED, "uses memory while it is lent"),
    ("a core that says its memory is larger",
     append(GZIP_CORE, "namespace LeanGz.Core\n" + DOC + "def planted {n c : UInt64} (m : Mem n c 1) (r : Record n c 2) : Mem n c 2 :=\n"
            "  .of m.place r\nend LeanGz.Core\n"),
     COMPILED, "planted uses LeanGz.Core.Mem.of, which only the memory's unit may"),
    ("a core that decides by an address",
     append(GZIP_CORE, "namespace LeanGz.Core\n" + DOC + "def planted {n : UInt64} (t : Input n) : UInt64 := t.address\nend LeanGz.Core\n"),
     COMPILED, "planted uses LeanGz.Core.Input.address, which only the memory's unit may"),
    ("a core that runs other code than it proves",
     append(GZIP_CORE, "namespace LeanGz.Core\n" + DOC + "def plantedOther (v : UInt64) : UInt64 := v + 1\n"
            + DOC + "@[implemented_by plantedOther] def planted (v : UInt64) : UInt64 := v\nend LeanGz.Core\n"),
     COMPILED, "planted runs LeanGz.Core.plantedOther in its place"),
    ("another mark at the start of a gzip member", replace(GZIP_CORE, "0x088b1f", "0x088b1e"),
     FACE_GZIP, "Gzip/Refinement.lean"),
    ("a checksum that is not compared", replace(GZIP_CORE, "if sent &&& 0xffffffff ≠ crc then", "if crc ≠ crc then"),
     FACE_GZIP, "Gzip/Refinement.lean"),
    ("a checksum of too few bytes", replace(GZIP_CORE, "out old (written - old)", "out old (written - old - 1)"),
     FACE_GZIP, "Gzip/Impl.lean"),
    ("an input lent from the wrong byte", replace(MEMORY, "⟨t.address + start,", "⟨t.address + start + 1,"),
     FACE_GZIP, "Memory/Refinement.lean"),
    ("the output lent from the wrong byte", replace(MEMORY, ".of (o.address + start)", ".of (o.address + start + 1)"),
     FACE_GZIP, "Memory/Refinement.lean"),
    ("a refusal by another name", replace(GZIP_CODE, "10 => Answer::Refused(Refusal::WrongChecksum)",
                                          "10 => Answer::Refused(Refusal::WrongLength)"),
     REPLAY, "gzip, compiled from Lean: after "),
    ("another kernel than the pinned one", replace("scripts/kernel.py", 'KERNEL_SHA256 = "4', 'KERNEL_SHA256 = "5'),
     KERNEL, "the kernel in the package is not the pinned one"),
    ("a real file that does not hold what is expected",
     replace("scripts/test_cores.py", "write_bytes(real_kernel()[2])", 'write_bytes(real_kernel()[2][:-1] + b"\1")'),
     CORES, "'a real file, at most 65536 bytes a call: right'] in:"),
    ("changed files that are not replayed", replace("rust/lean-gz-test/src/main.rs", ".skip(1)", ".skip(2)"),
     CORES, "FAILED  host: no ['inflate, changed files"),
    ("an answer that is not the specification's",
     replace(VECTORS, '.badStoredLength => "2 length"', '.badStoredLength => "2 type"'), REPLAY, "one differs"),
    ("a store that does not do what the model says",
     replace(MEMORY, "((uint8_t *)#5)[#6] = (uint8_t)#7", "((uint8_t *)#5)[#6] = (uint8_t)(#7 + 1)"),
     REPLAY, "a wrong byte"),
    ("a store past the end, on the target",
     replace(MEMORY, "&v, 8); #4; })", "&v, 8); ((uint8_t *)#5)[#6 + 8] = 0; #4; })"),
     CORES, "FAILED  virt"),
    ("a load from the wrong byte", replace(MEMORY, "(uint8_t const *)#5 + #6, 8)", "(uint8_t const *)#5 + #6 + 1, 8)"),
     C_TEXTS, "Mem_inputWord: compiles to"),
    ("a store that reads past a variable", replace(MEMORY, "#6, &v, 4)", "#6, &v, 8)"),
     C_TEXTS, "Mem_putHalf: not optimized, reaches memory by"),
    ("a C text with a loop", replace(MEMORY, "((uint8_t *)#5)[#6] = (uint8_t)#7,", "({ for (volatile int k = 0; k < 3; k++) {} 0; }),"),
     C_TEXTS, "Mem_putByte: compiles to"),
    ("a C text that nobody has checked",
     append(MEMORY, DOC + '@[extern c inline "#1"]\ndef LeanGz.Core.planted (x : UInt64) : UInt64 := x\n'),
     C_TEXTS, "planted: a C text that is not on the list"),
    ("a C text outside the cores' namespace",
     append(MEMORY, DOC + '@[extern c inline "#1"]\ndef LeanGz.planted (x : UInt64) : UInt64 := x\n'),
     C_TEXTS, "LeanGz_planted: a C text that is not on the list"),
    ("a C text that is gone", replace("scripts/check_memory.py", "EXPECTED = {", 'EXPECTED = {"Mem_planted": [],'),
     C_TEXTS, "Mem_planted: on the list, but there is no such C text"),
    ("a call that takes too much stack",
     replace(FACE_CODE, "let first = match", "core::hint::black_box(&mut [0u8; 1024]);\n        let first = match"),
     CORES, "bytes of stack is too much"),
    ("a decoder that is over the budget", slower(8), CORES, "over budget: an arm64 kernel, Image.gz: "),
    ("a decoder so slow that the counter goes round", slower(100), CORES, "an arm64 kernel, Image.gz: wrong answer"),
    ("unsafe where it may not be",
     append("rust/lean-gz-test/src/written.rs", "/// Planted.\n/// # Safety\n/// None.\npub(crate) unsafe fn planted() {}\n"),
     UNSAFE, "lean-gz-test/src/written.rs: `unsafe` is not allowed here"),
    ("a listed file with no unsafe",
     replace("scripts/check_unsafe.py", "ALLOWED = {", 'ALLOWED = {"lean-gz-test/src/replay.rs",'),
     UNSAFE, "the compiler sees no `unsafe`"),
    ("287 literal codes let through", replace(INFLATE, "≤ 286 then", "≤ 288 then"), COMPARE, "UNEXPLAINED"),
    ("a reserved flag let through", replace(GZIP, "32 ≤ flags", "64 ≤ flags"), COMPARE, "UNEXPLAINED"),
]


def run(case):
    """What the gate missed, or `None` if it caught the fault."""
    _, change, gate, expected = case
    with tempfile.TemporaryDirectory() as directory:
        tree = pathlib.Path(directory) / "tree"
        shutil.copytree(ROOT, tree, ignore=shutil.ignore_patterns(".git", "target", "__pycache__"))
        subprocess.run(["git", "init", "-q"], cwd=tree, check=True)
        change(tree)
        done = subprocess.run(gate, cwd=tree, capture_output=True, text=True)
    said = done.stdout + done.stderr
    if done.returncode != 0 and expected in said:
        return None
    return f"exit {done.returncode}, expected {expected!r} in:\n{said[-2000:]}"


def main():
    chosen = [case for case in CASES if not sys.argv[1:] or any(w in case[0] for w in sys.argv[1:])]
    failed = 0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for case, missed in zip(chosen, pool.map(run, chosen)):
            failed += missed is not None
            print(f"MISSED  {case[0]}: {missed}" if missed else f"ok      {case[0]}")
    print(f"gates: {len(chosen) - failed} of {len(chosen)} planted faults caught")
    return 1 if failed or not chosen else 0


if __name__ == "__main__":
    sys.exit(main())
