<!-- SPDX-License-Identifier: MIT -->
# Trial: safe Rust, proved through Aeneas

**This is evidence for a choice, not part of Lean-gz.** It stays on its own branch. The maintainer
asked for it on 24 December 2026, before the real decoder is written: should that be Lean compiled
to C, as in the stored-block pilot, or safe Rust that [Aeneas](https://github.com/AeneasVerif/aeneas)
translates to Lean?

## Result

**The Rust route works.** The copy inside a stored block is safe Rust. An unmodified release of
Aeneas translates it, and the translation is unchanged and builds on Lean 4.28.0 with no Mathlib.
For every input it is proved to:

- end without a panic, in `count / 8` rounds and then `count % 8`;
- write exactly the right bytes, and leave the rest of the output as it was;
- refuse a request that does not fit, and then change nothing.

It takes the axioms `propext`, `Classical.choice` and `Quot.sound` only.

**We recommend staying with Lean for the decoder.** On these inputs it is as fast or faster, it
meets the promises as they are written, and it asks nothing unusual of Odo's build. The best reason
to choose Rust is safety: there a mistake in the proof or in a tool cannot corrupt memory.

## The two routes

| | Lean, compiled to C | Safe Rust, through Aeneas |
|---|---|---|
| Proved so far | the whole stored-block decoder | the copy only |
| Large blocks, against Lean | 1.00 | 1.00 |
| Blocks of 64 bytes or fewer, against Lean | 1.00 | 1.23 to 1.52 |
| Build flag on the Rust target | none | needs one that Rust calls unstable, or copies 8 times slower |
| Can a mistake in the proof or its tools corrupt memory? | yes | no: the Rust compiler checks each access |
| `unsafe` | one call for each entry | none |
| Trusted for "the right bytes" | Lean's compiler, the C text of 10 definitions, clang | Aeneas, Charon, our 174 lines on what Rust means, rustc |
| The promises as written | all of `Decoder.Keeps` is met | the access list and the count of rounds need another form |

### Speed

Instructions, not times. Same inputs, machine and method as
[`docs/MEASUREMENTS.md`](../docs/MEASUREMENTS.md), with unaligned loads allowed in Rust.

| Input | Lean pilot | Rust, by hand | The same with the proved copy | Trial's decoder | Trial / Lean | Trial / by hand |
|---|---:|---:|---:|---:|---:|---:|
| 1 MiB in blocks of 65,535 bytes | 394,750 | 394,859 | 394,957 | 395,081 | 1.00 | 1.00 |
| the same, 4,096 bytes a call | 429,861 | 417,308 | 418,140 | 425,198 | 0.99 | 1.02 |
| blocks of 1,000 bytes | 426,126 | 443,091 | 443,093 | 451,089 | 1.06 | 1.02 |
| blocks of 64 bytes | 710,126 | 850,091 | 840,093 | 1,080,089 | 1.52 | 1.27 |
| blocks of 8 bytes | 5,200,126 | 6,700,091 | 6,400,093 | 7,000,089 | 1.35 | 1.04 |
| blocks of 7 bytes | 7,000,126 | 8,500,091 | 8,900,093 | 8,600,089 | 1.23 | 1.01 |
| empty blocks | 3,600,126 | 5,300,091 | 5,100,093 | 4,800,089 | 1.33 | 0.91 |

- **"The same with the proved copy"** is the pilot's comparison decoder with only its copy
  replaced. **"Trial's decoder"** is `rust-stored`, written for Aeneas. Only its copy is
  proved. Both give the specification's 11,010 answers on the emulated target.
- **The unstable flag** is `-C target-feature=-strict-align`. Without it the first case takes
  3,147,490 instructions. Rust offers it for a whole build only, so Odo would have to set it. The
  Lean route sets the same thing for its own C code.
- **The trial's decoder still holds bounds and overflow checks** that the proof shows cannot fail.
  The first version took 1,260,099 instructions for blocks of 64 bytes. Writing the slices
  differently removed some checks.
- **Stack:** 256 bytes, against 376.
- **Raspberry Pi 5.** Every count was the same on the emulated board of `rpi5_machine`, at commit
  `7128b02`.
- **Not measured:** the table lookups of a compressed block, where checks would matter most.

### Proof effort

Lines that are not blank, for the copy alone:

| | Lean, compiled to C | Safe Rust, through Aeneas |
|---|---:|---:|
| The code that runs | 61, with its proofs of bounds | 24 |
| Its proof | 81 | 238, with rules for loops and slices that others could use |
| Written once, for any core | 326 (memory, the loop, and rules for them) | 195 (what Rust operations mean) |
| Written by Aeneas | none | 131 |

The Rust is easier to read and the proof is longer, because each check has to be shown to pass. The
Lean copy also proves its list of accesses. Neither proof was hard. All of `Proof.lean` checks in
about four seconds.

### Trust

- **In bounds.** Safe Rust cannot reach outside its slices, whatever Aeneas or the proof gets wrong.
  The worst result is a wrong byte or a panic. In the Lean route a mistake in the trusted C text or
  in Lean's compiler could be a write outside the output.
- **Exact.** Here the Rust route trusts more. Nobody has proved that Aeneas and Charon translate
  correctly, or that `lean/Aeneas.lean` says what Rust does. As evidence, the translation and the
  Rust gave the same answer on 272,477 cases, with offsets that overflow among them.
- **Planted faults.** Four mistakes in the Rust each broke the proof: a weaker check of the output's
  size, a copy that reads one byte late, a wrong byte in the last loop, and a last byte left out.

## What choosing Rust would change

1. `CLAUDE.md` and the brief: no second version beside a Lean model, and no tool like Aeneas.
2. `Promises.lean`. A translation has no list of loads and stores, and no count of rounds. "In
   bounds" would become "no panic". "Reads only history it wrote" would become "the answer does
   not depend on what the output held". The count of rounds is a theorem about each loop here.
3. Odo's build would set the flag above.
4. The Rust lints. They forbid indexing and unchecked arithmetic, which this copy uses because the
   proof shows that they cannot fail.

Odo would not need Aeneas or Mathlib: the translation is committed and builds on Lean core.

## What we learned about Aeneas

- **It wrote what follows an `if` twice,** once for each arm, when a decoder chose the smaller of two
  numbers in place. A small function avoids that. Inflate would need care with it.
- **It translates the whole stored-block decoder too,** in a few seconds, with no part left
  out. Nothing is proved of that translation, and it is not committed.
- **`as_chunks` is unknown to it,** so the copy uses ranges and `copy_from_slice`.
- **Our library has its library's name,** `Aeneas`, so that the translation needs no edit.

## Reproduce it

```bash
trial/check.sh               # the proof, and the translation against the Rust
trial/translate.sh --check   # fetches the pinned Aeneas and translates again
scripts/test_cores.py        # the instruction counts
```

Aeneas is release `nightly-2026.12.24-e70d34e`, with Charon `bea3fcc2` inside it.
`translate.sh` checks its SHA-256. On this branch `scripts/check.sh` fails: its gates refuse the
trial's crates, as they should, and files that tools write have no license line.
