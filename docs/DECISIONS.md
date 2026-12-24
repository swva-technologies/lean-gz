<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 24 December 2026. "Default"
marks a technical choice made while planning; the maintainer can change any of them by saying
so. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The name is Lean-gz: Lean library `LeanGz`, crates `lean-gz-crc32`, `lean-gz-inflate` and `lean-gz`, C symbols `lean_gz_*` | Maintainer |
| D2 | A decoder only, for one DEFLATE stream or one gzip member at a time | Maintainer |
| D3 | Cores are written in Lean 4.28.0, compiled to C and linked into Rust, without Lean's runtime | Maintainer |
| D4 | No third-party code, and nothing from `lean-zip` | Maintainer |
| D5 | MIT license. The repository was created with the text of GPL-3.0, which this replaces | Maintainer |
| D6 | What the RFCs leave open is settled in [`FORMAT.md`](FORMAT.md) | Default, within the brief |
| D7 | Bounds and work are promised about a record that the Lean model keeps of each load, store and round | Default |
| D8 | "More" is answered exactly when the limit is reached and another byte is due | Default |
| D9 | One script, `scripts/check.sh`, is everything CI runs | Default |

## D7: How bounds and work are stated

A Lean function has no memory and no running time, so "reads only inside the input" and
"a bounded number of steps" need something to be about. The model of a core's memory keeps two
records that cost nothing in the compiled code: a list of the loads and stores, and a count of
the rounds of its loops.

They are honest only if a core cannot leave them out. So every load and store goes through the
few trusted functions, which add to the list, and every loop is one shared function, which adds
to the count. An audit refuses a core that reaches memory or repeats in any other way. The
method for loops is lean-boot's D7. The record of loads is new here, and the pilot tests
whether it can be kept without cost.

The specification also says what a call changed, so a store that left no record would break
`changes_are_stores`. A load that left none is what the audit is for.

## D8: Bounded calls

A call may write at most `limit` more bytes. It answers `more` only if it wrote that many and
the specification has another byte after them. So the answer to any sequence of calls is
fixed, which makes `resumable` provable, and a caller that allows at least one byte a call
needs no more calls than there are bytes, or one if there are none. When the input ends or is refused after the
last allowed byte, that call says so.
