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
| D10 | A core gets one opaque value for both memories, the work area's address, and the output's address beside it (form A) | Default, measured |
| D11 | A load takes a proof that the record already holds it | Default |
| D12 | Cores are compiled with unaligned loads allowed and tuned for the Cortex-A76 | Default |
| D13 | The build of a core, the audit of its compiled form, and the Rust gates are taken from lean-boot, which has the same owner and license | Default |
| D14 | CRC-32 takes eight bytes a round, with eight tables that it computes in 8 KiB of the caller's memory | Default, measured |
| D15 | A call whose answer is one word gives it back as a word, typed as a `Reply` that no core can read | Default |
| D16 | The finished decoder takes at most 1.25 times the instructions of the direct Rust version on a real arm64 kernel. Step 7 makes it a CI gate | Maintainer, 24 December 2026, after the pilot |
| D17 | Code tables look up 11 bits for literals and 8 for distances. Longer words are found from the order of the words, without second tables | Default, measured |
| D18 | Inflate keeps its whole state in the work area between rounds of its outer loop, and builds the tables of the fixed codes only when a dynamic block has overwritten them | Default |
| D19 | A load of the output takes a proof that it is inside the region. That those bytes were written is proved of the whole core, not carried by the load | Default |
| D20 | No copy writes past the bytes that it is asked for, and a call may take 1,024 bytes of stack in the test | Default, measured |
| D21 | A core may call another on part of its memory. It lends that part and touches none of its memory until it gets it back | Default |
| D22 | Gzip adds the bytes of a call to the checksum when the DEFLATE decoder is done with them, not while it writes them | Default, measured |
| D23 | The real kernel for tests is Ubuntu 24.04's first one for the Raspberry Pi, fetched from Ubuntu's archive | Default |

## D7: How bounds and work are stated

A Lean function has no memory and no running time, so "reads only inside the input" and
"a bounded number of steps" need something to be about. The model of a core's memory keeps two
records that cost nothing in the compiled code: a list of the loads and stores, and a count of
the rounds of its loops.

They are honest only if a core cannot leave them out. So every load and store goes through the
few trusted functions, which add to the list, and every loop is one shared function, which adds
to the count. An audit refuses a core that reaches memory or repeats in any other way. The
method for loops is lean-boot's D7. The record of loads is new here. The
pilot showed that it can be kept without cost (D11).

The specification also says what a call changed, so a store that left no record would break
`changes_are_stores`. A load that left none is what the audit is for.

## D8: Bounded calls

A call may write at most `limit` more bytes. It answers `more` only if it wrote that many and
the specification has another byte after them. So the answer to any sequence of calls is
fixed, which makes `resumable` provable, and a caller that allows at least one byte a call
needs no more calls than there are bytes, or one if there are none. When the input ends or is refused after the
last allowed byte, that call says so.

## D10: How a core changes two memories

Lean allocates to return a pair, so one value has to stand for both the output and the work area.
We measured three ways on the stored-block decoder ([`MEASUREMENTS.md`](MEASUREMENTS.md)). In the
chosen one the value is the work area's address, and the output's address is a separate argument
that only the stores into the output use. Both stay in registers. A table of two pointers cost
1.58 times the Rust version, because C reloads the pointers after each store. Placing the output
right after the work area saves at most 8% more, and would cost Odo guest RAM or a copy.

## D11: How a load gets on the record

A store returns the memory, so it adds itself to the record. A load returns only a word. Returning
the memory too would allocate. So a load takes a proof that the newest entry of the record is that very
load, and the entry is added just before by a function that compiles to nothing. A core that
loads without recording does not type-check. The memory value also carries the proofs that every
entry is inside its region and that every change was stored, so `in_bounds` and
`changes_are_stores` hold for any core by construction.

## D12: Compiler flags

`-munaligned-access` lets a core move eight bytes at any address, which needs normal memory with the
MMU on. Odo must give a core only such memory. The Rust version that may not do this takes eight
times the instructions on the same copy.
`-mtune=cortex-a76` makes clang unroll the copy. It allows no instruction that another AArch64
processor lacks.

## D14: How the checksum is computed

The checksum is linear, so each byte's share of it can be looked up on its own. A round takes
eight bytes of input and looks up eight shares. The tables have 2,048 entries of 32 bits. They are
computed, 256 rounds in all, because Lean would set a constant table in an initializer that never
runs. Two entries share a 64-bit word, so the tables need no new trusted load.

Sixteen bytes a round would take twice the memory and about as many instructions a byte, since
each byte still needs its own lookup. The processor's CRC32 instructions would take about a
twelfth of the instructions, and would join the list of what is trusted. The brief allows them only if
a measurement shows the need. That is a question for the whole gzip decoder, so it is in step 7
of the plan.

## D15: A call that returns a word

`update` stores nothing, so one set of tables can serve many callers through a shared
reference. But what it loaded and how often it went round are in the record that the memory value
carries, and returning a pair would allocate. So it returns a `Reply`. In the model that is the
word and the memory, and in C it is the word alone, in a pointer's type. A core that read a field
of one would read memory at that number, and the audit of the compiled form refuses that.

The shared loop now goes on into a function when its rounds run out, so that a loop can hand its
words to what follows. The pilot's instruction counts did not change.

## D17: How a symbol is looked up

The next 11 bits, or 8 for a distance, are an index into a table. Its entry holds the symbol and the
length of its word. A longer word has no entry there. To find one, the core compares the next
bits with a limit for each length, and then the word's place among all words gives its symbol.

Other decoders give longer words second tables. Their size depends on the code, and its worst
case is a number that has to be searched for and then proved. Here the memory is plain from the
size of the alphabet: the table, one word for each symbol and 48 more. The price is up to four
rounds for a long word, or seven for a distance.

**The sizes come from one kernel,** Debian's arm64 image of Linux 7.3.11 compressed by `gzip -9`.
Of its literals and lengths, 0.30% have words of more than 11 bits, and 2.26% more than 10. Of its
distances, 0.19% have more than 8. A table of 11 bits takes 512 more rounds to build than
one of 10, over blocks that hold about 16,800 symbols.

The words are compared as numbers with the first bit highest, while DEFLATE has it lowest. The core
swaps the bits in four steps, and clang makes one instruction of them. No trusted operation was
needed for it.

A build fills the table for one length after another, and doubles it in between by copying. So its
rounds have a bound that does not depend on the code.

## D18: How a call stops and goes on

The outer loop has two steps: finish what is left of a block, then read the next header. What is left
is in the work area: the place in the input, the bit buffer, the kind of block, and the rest of a match
or of a stored block. A call that goes on starts like any other round, so there is no second
way into the decoder, and one theorem covers both.

A match that crosses the limit is copied as far as the limit goes. The rest is kept.

A later call checks the few numbers that its stores depend on. So a work area that somebody changed
between two calls can give a wrong answer, but no store outside the memory.

The last eight bytes of the input are kept as a word from the start. Near the end of the input the
buffer is filled from that word, without a loop over single bytes.

## D19: Loads of the output

`in_bounds` promises that a load of the output reads only bytes that these calls wrote. A proof of that at
each load would need the whole list of stores there, and would make the core's code carry the
invariant. So the load itself takes a proof that it is inside the region, as each other load
does. `Backed`, in `Refinement/Memory.lean`, then says of the recorded list that every loaded byte
was stored before, and the proof of each copy keeps it.

## D20: Copies end where they should

Many decoders copy a match in fixed pieces and write past its end, because the next bytes will be written
anyway. Promise 3 says that bytes past the answer's length stay as they were, so a core that did it would
have to know that there is room, and still break the promise at a call's limit. This one copies eight
bytes at a time and ends with a piece that overlaps the one before. It meets the budget that way, so
we did not measure the other.

## D21: One core calls another

Gzip is made of two cores that are proved already. It hands the DEFLATE decoder the input after the header
and the front of the work area, and the CRC-32 core a part of the output as its input. In C each is an
address and an offset. In the model the other core gets memory of its own, with an empty record, and what
it stored and its record come back with each access moved to where it falls. So the proofs of both cores are
used as they are, and the bounds and the work of the whole follow.

While memory is lent there are two addresses into it. That is right only if the lender leaves it alone, and
the type system does not say so. The audit of the compiled form does: between lending and giving back it
allows calls that do not name the lent memory, and nothing else. The six one-line C texts for this join the
trusted ones, and nothing outside `Memory.lean` can use them alone.

## D22: When the checksum is computed

The brief asks for a checksum that is kept up as bytes come out. It is kept up once a call: the
decoder writes at most `limit` bytes, and then those are summed. Doing it inside the decoder's loop would
have made a second decoder with a second proof, and a match would be summed in pieces of a few bytes. The
price is that a call reads its new bytes again. A caller with a limit has them read again soon after they are
written. We have not measured what that means in time.

The bytes of a call that answers "more" are not checked against anything yet, because the checksum is at the
end of the file. Only "done" says that they are right.

## D23: Which kernel

It is a real `Image.gz` for the first board, as its distributor made it. Debian's arm64 packages hold the
kernel without gzip, so a test would have to compress it first. Ubuntu's package does not compress its
files, so the kernel is a run of the package's bytes, and nothing has to parse the package. Both are
pinned by SHA-256. If the archive drops it, the test fails and names the address.
