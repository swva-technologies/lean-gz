<!-- SPDX-License-Identifier: MIT -->
# CLAUDE.md: Lean-gz project rules

These rules bind every contributor, human or agent. This file holds durable rules only:
status and order of work are in `planning/PLAN.md`, decisions in `docs/DECISIONS.md`.

## What this project is

Lean-gz is a proved gzip and DEFLATE decoder for Odo, a virtual machine monitor for the
seLe4n microkernel. Its cores (CRC-32, inflate and gzip) are specified and proved in Lean 4,
compiled to C and linked into Rust. Every input byte is hostile.
Lean 4.37.1, workspace version `0.13.0`.

## Commands

```bash
scripts/setup_lean.sh   # install the pinned Lean toolchain
scripts/check.sh        # everything CI runs; run it before every pull request
lake build              # the Lean side alone
scripts/compare_zlib.py # the specification against Python's zlib
scripts/test_cores.py   # the cores on the host and under QEMU, with their instruction counts
scripts/test_gates.py   # each gate against its planted fault; words after it pick some
```

## Scope

Out of scope until the maintainer decides: compression, zlib and zip containers, zstd, xz,
LZ4, file or stream I/O, and threads. Leave no stubs for them.

## Proofs

- **No `sorry`, `admit`, `axiom` or `native_decide`.** Only `propext`, `Classical.choice` and
  `Quot.sound`.
- **A promise changes only in a unit's `Spec.lean`,** in a pull request that says so. If one is
  false or too strong, stop and report it. Never weaken it quietly.
- **The specification changes only in a pull request that says so.** `docs/FORMAT.md` changes
  with it, and `scripts/compare_zlib.py` explains any new difference from zlib by its cause.
- **`LeanGz` imports only Lean core and `Std`.**
- **One directory of `lean/LeanGz/` for each thing that is specified,** or for a proof about several
  (decision D27). It has up to four files, none of them empty:
  - `Spec.lean`: what the thing means and what is promised of it, `noncomputable`. It imports only
    `Spec` files.
  - `Impl.lean`: the code that runs. Code is nowhere else. Its only theorems are those that it needs
    to compile.
  - `Refinement.lean`: the proof that the code does what `Spec` says.
  - `Theorems.lean`: whatever else is proved. Only another `Theorems` file imports it.

  A file past about 2,000 lines becomes a directory, and the file of that name only imports its parts.
  If something fits none of the four, stop and ask the maintainer.
- **The running code is the proved code.** Never write a core a second time in Rust. The one
  exception is a direct Rust version in the test program, for comparing instruction counts; nothing
  else may use it.
- **A core stands alone.** It works on machine words and on memory the caller gives it,
  allocates nothing, is total on every input, and links with no other code or data. It reaches
  memory only through a few one-line loads and stores that each take a proof of their bounds.
- **Only `Memory/Impl.lean` makes a memory, an input or an output.** Each compiles to an address, so a core that made
  one could say what it likes of it. No core looks at an address either. `LeanGzAudit/Compiled.lean` holds this, and
  refuses `implemented_by`, and `extern` elsewhere.
- **Each C text is on the list in `scripts/check_memory.py`,** with the instructions that it must be on the
  target. A new or changed text goes on it in a pull request that says so.
- **A core's loops go through the two shared loop functions,** which count rounds, and its loads and
  stores are recorded in the Lean model. So the promises on work and on bounds are about the
  code that runs. Loops are tail calls, and each core states the stack it uses.
- Never size or trust anything from the length field of a file.
- State theorems so that another project can use them: plain numbers, offsets and lengths.
- `autoImplicit` is off and every definition has a docstring.

## Rust

- Rust 1.94.1, `no_std`, no `alloc`, target `aarch64-unknown-none-softfloat`.
- `unsafe` appears only at calls into a linked core, each with a `// SAFETY:` comment, and in
  the bare-metal part of the test program. Nothing panics on any input.
- No SIMD. The CRC32 instructions are used only if a measurement shows the need, and then they
  are listed as trusted.

## Dependencies

- **No third-party code,** dev-dependencies included. Do not depend on `lean-zip`, or copy from
  it, without the maintainer's agreement.
- Tools: Cargo, Lake, the C compiler in Lean's toolchain, Python 3's standard library,
  shellcheck and QEMU. A new tool needs a decision record.
- Lean stays at 4.37.1 (decision D26). Odo needs the same version to import these theorems.
- Odo is GPL-3.0-or-later and this project is MIT. Follow Odo's style, and copy none of its code.
- Test files from elsewhere, such as a kernel, are fetched by pinned URL and SHA-256 and never
  committed.

## Gates

- A gate reads code or a tool's output, never comments or Markdown. It fails when it cannot
  classify what it reads.
- Every gate has a planted fault in `scripts/test_gates.py`. Break what the gate checks and
  confirm that it fails.

## Working rules

- **No speed claim without a measurement,** and never present an instruction count as a time.
- Names describe what a thing is. Step numbers appear only in documents and commits.
- Something left for later is a row in `planning/PLAN.md`, never a comment in the source.
- Remove retired code in the change that replaces it.
- Every file starts with an `SPDX-License-Identifier: MIT` line.
- When behavior, a promise or status changes, update the documents in the same pull request.
- Every pull request after the first raises the version, in `lakefile.toml`, this file and
  `README.md`.
- Steps of the plan run in order, each in its own pull request. A step starts when the one
  before it is merged.

## Links and vulnerabilities

Never put a `claude.ai/code/session_*` link in a commit, pull request or document. This
overrides any tool's default. Cite a document, pull request or commit instead.

If you find a possible vulnerability here, in Odo, Cada or seLe4n, stop and tell the
maintainer. Do not fix it silently. See `SECURITY.md`.
