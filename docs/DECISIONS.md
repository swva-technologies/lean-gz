<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 24 December 2026. "Default"
marks a technical choice made while planning; the maintainer can change any of them by saying
so. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The name is Lean-gz: Lean library `LeanGz`, crates `lean-gz-crc32`, `lean-gz-inflate` and `lean-gz`, C symbols `lean_gz_*` | Maintainer |
| D2 | A decoder only, for one DEFLATE stream or one gzip member at a time | Maintainer |
| D3 | Cores are written in Lean 4.37.1, compiled to C and linked into Rust, without Lean's runtime | Maintainer |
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
| D14 | Replaced by D25: CRC-32 took eight bytes a round, with eight tables in 8 KiB of the caller's memory | Default, measured |
| D15 | A call whose answer is one word gives it back as a word, typed as a `Reply` that no core can read | Default |
| D16 | The finished decoder takes at most 1.25 times the instructions of the direct Rust version on a real arm64 kernel. Step 7 makes it a CI gate | Maintainer, 24 December 2026, after the pilot |
| D17 | Code tables look up 11 bits for literals and 8 for distances. Longer words are found from the order of the words, without second tables | Default, measured |
| D18 | Inflate keeps its whole state in the work area between rounds of its outer loop, and builds the tables of the fixed codes only when a dynamic block has overwritten them | Default |
| D19 | A load of the output takes a proof that it is inside the region. That those bytes were written is proved of the whole core, not carried by the load | Default |
| D20 | No copy writes past the bytes that it is asked for, and a call may take 1,024 bytes of stack in the test | Default, measured |
| D21 | A core may call another on part of its memory. It lends that part and touches none of its memory until it gets it back | Default |
| D22 | Gzip adds the bytes of a call to the checksum when the DEFLATE decoder is done with them, not while it writes them | Default, measured |
| D23 | The real kernel for tests is Ubuntu 24.04's first one for the Raspberry Pi, fetched from Ubuntu's archive | Default |
| D24 | CI holds all three measurements of the real kernel to the budget of D16, beside the Rust version with unaligned loads | Default, within D16 |
| D25 | CRC-32 moves each word of the input to four later places, by the method of Chorba. It has no tables, and does not use the processor's CRC32 instructions | Maintainer, 25 December 2026, from measurements |
| D26 | Lean is 4.37.1, and was 4.28.0 before | Maintainer, 25 December 2026 |
| D27 | The Lean files are laid out by unit: a directory for each thing that is specified, with `Spec`, `Impl`, `Refinement` and `Theorems`. A gate checks the imports, and another that only `Impl` has code | Maintainer, 26 December 2026 |
| D28 | The specification does not run. Tests run a copy of it that is compiled for them | Maintainer, 26 December 2026, with the map of D27 |
| D29 | CI holds each trusted C text to the instructions that it must be. Then the texts that Lean can do without go | Maintainer, 28 December 2026. The form of the gate is a default |
| D30 | Lean's compiler drops the record from a memory, and only the memory's unit may make one | Maintainer, 28 December 2026. The form of `Mem` and of the gate is a default |
| D31 | Addresses and replies are plain words, and what an input holds depends on its address | Maintainer, 28 December 2026. The form of `Input` is a default |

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
load, and the entry is added just before by a function that compiles to nothing (decision D30). A core that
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

This was the core of steps 3 to 6. D25 replaced it.

## D15: A call that returns a word

`update` stores nothing. But what it loaded and how often it went round are in the record that the memory value
carries, and returning a pair would allocate. So it returns a `Reply`. In the model that is the
word and the record of the memory, and in C it is the word alone (decision D31). A core that took the word would lose
the record, and the audit refuses that.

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
does. `Backed`, in `Memory/Refinement.lean`, then says of the recorded list that every loaded byte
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
address. In the model the other core gets memory of its own, with an empty record, and what
it stored and its record come back with each access moved to where it falls. So the proofs of both cores are
used as they are, and the bounds and the work of the whole follow.

The DEFLATE decoder takes the memory over and gives it back, so there is one owner all the time. The CRC-32 core gives
back a word, so while it works there are two references to the memory. It has no output and no work area to store in.
The audit of the compiled form also holds the lender to leave the memory alone: between lending and giving back it
allows calls that do not name the lent memory, and nothing else. Two one-line C texts for this are among the
trusted ones, and nothing outside `Memory/Impl.lean` can use them (decision D31).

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

## D24: The gate on speed

`scripts/test_cores.py` counts the instructions of the core and of the direct Rust version in one run, on the
emulated Cortex-A76. It fails if the core takes more than 1.25 times as many on the real kernel, whole, in calls
of 65,536 bytes, or as a DEFLATE stream alone. A count that is missing fails too. So does one of more than
2^32 instructions, which the counter cannot hold: a count that went round would make a slow core look fast.

The other inputs are measured and printed, but have no budget. The budget is a ratio, so a slower Rust version
would loosen it. A change to those files in `rust/lean-gz-test/src/` needs that look in review.

## D25: A checksum without tables

A step of CRC-32 is linear, and the polynomial divides `x^300 + x^155 + x^117 + x^89 + 1`. So a word of the input can
be taken away and added again 145, 183, 211 and 300 bits later, and the state in the end is the same. On AArch64
that is about ten instructions for eight bytes, since a shift and an exclusive or are one. The last 40 to 78 bytes
go bit by bit. The method is Chorba, by Sam Russell
([arXiv 2412.16398](https://arxiv.org/abs/2412.16398)). We found the polynomial by our own search, and no
code comes from elsewhere.

We measured three ways on the real kernel, all of them in the whole decoder and with Lean 4.28.0:

| Checksum | Instructions | Against the tables |
|---|---:|---:|
| tables (D14) | 500,602,690 | |
| **moving words** | 411,783,350 | 17.7% fewer |
| the CRC32 instructions, a trial without a proof | 386,605,850 | 22.8% fewer |

The instructions would save 5 points more. For that, what they mean in Lean would be trusted, and a host without them would
test other code. Moving words adds nothing to what is trusted, and a proof covers it.

- **What got better besides:** no 8 KiB of tables, no call to fill them, and a small gzip member took 23,427
  instructions in place of 75,337.
- **What got worse:** a short checksum on its own. A GPT header of 92 bytes took 2,318 instructions, and 457 with
  tables that were filled already for 52,778.
- **Five words of state and a place in the input** are more than the shared loop holds, so there is a second one with
  six words. Both count their rounds. One made out of the other was tried, and Lean then allocates.

## D26: Lean 4.37.1

The maintainer asked for it on 2026-12-25, during step 7. No promise, specification or core changed for it, apart
from the names of lemmas in two bounds proofs. On the real kernel the decoder takes 0.8% fewer instructions than
with 4.28.0.

Two things follow. Odo can import the theorems only once it uses 4.37.1 itself, because Lean does not load the
compiled files of another version. And Lean now keeps lists of axioms in its compiled files. The audit does not
use them: it walks the proofs.

## D27: One directory for each thing that is specified

Before, a directory held one kind of file for the whole library, and what belongs to one thing was in five
places. 88 definitions outside the cores had compiled code, and 47 theorems were behind the
code in the import graph. Now a reader of a promise opens one `Spec` file and those that it imports, and the audit makes
sure that no code and no proof is among them.

`LeanGzAudit/Roles.lean` says which file holds what. `LeanGzAudit/Layout.lean` reads the modules and their imports from Lean's environment.
`LeanGzAudit/Compiled.lean` reads the compiled form of every module, and refuses code outside an `Impl` file. Code that Lean makes for a type
is allowed: its fields, the choice between its constructors, and the instances that it derives. So is
that of a tactic, and of the lemmas about a `match`.

Three things follow from the rules:

- **Theorems that a definition needs stay beside it.** A recursion of the specification needs a proof that it
  ends, so those lemmas are in `Spec` files.
- **What only a proof uses is in `Refinement`,** definitions included. They are `noncomputable`.
- **`Theorems` is small.** Most of what was proved about the specification alone is used by a refinement.

## D28: The specification does not run

A definition that is compiled could be linked in place of the code that is proved. So those of the specification are
`noncomputable`. The examples, the comparison with zlib and the replay still need to run them.
`compile_specifications`, in `LeanGzAudit/SpecCopies.lean`, makes code for a definition from the
equation that Lean proved of it, and has a test's code use that where it names the definition. `Specifications.lean`
lists what the tests run.

Nothing new is trusted for the proofs. For the tests, as before, Lean's compiler has to be right about these
definitions. The replay's inputs and answers are the same bytes as before the change.

## D29: What each C text compiles to

Nothing proves that the C text of a load or a store does what the Lean definition beside it says. A core inlines the texts, so
their instructions cannot be found in it one by one. `LeanGzAudit/Alone.lean` has Lean make a function of each
text, with the types that a core gets, and `scripts/check_memory.py` compares its machine code with a list. A load is one
load, and a store is one store and a move that gives the memory back.

- **The texts come from Lean's environment,** so one that is not on the list is refused.
- **Each is compiled twice.** We planted a store that copies eight bytes out of a variable of four. That is
  undefined in C, and the optimizer made the right store of it here. Without the optimizer the store has the wrong width.
- **What is still trusted:** that the list says what the Lean definitions mean, and that the compiler does the same where
  it inlines a text.

lean-sha256 has no trusted load or store, because its core works on a block of fixed size. No exported call here has
an input of fixed size. To take the loads out, a loop and its index would have to move to Rust or C, where nothing is proved.

## D30: How the record costs nothing

The record of loads, stores and rounds was hidden by C texts that gave the memory back and ignored the rest. Nothing
proved that hiding it was right. Now `Mem` holds an address, a statement that says which record it is, and the proof
that there is one. Lean's compiler drops statements and proofs, so what is left is the address. Four texts are gone:
`noteInput`, `noteOutput`, `noteWork` and `tick` are ordinary Lean.

- **The promises are the same.** They speak of `Mem.record` and its fields, which are read out of the statement by
  choice. So they are `noncomputable`, and a core that tried to run one would not compile.
- **A forged memory would now compile to nothing.** `Mem.of m.place r` is the address of `m` with any record at all,
  and it makes no allocation that the audit could see. So `LeanGzAudit/Compiled.lean` also reads the Lean code of each
  core. It refuses whatever in the memory's unit gives back a memory, an address or a reply, but for a few definitions
  that say in the model what they do when they run.
- **If Lean stopped representing `Mem` by its address,** a core would allocate one, and the audit of the compiled form
  would refuse it.
- **Other code may not stand in for the proved code.** While we checked this, a planted function with `implemented_by`
  passed every audit: Lean ran one function, and the proofs were about another. No core had one. The audit now refuses
  it, and an `extern` outside the memory's unit.
- **The stores and the texts that lend memory keep their C text.** A store changes memory, and Lean has no other way
  to say that.

## D31: Addresses are plain words

An input, an output and a reply had the type of a Lean object, though each was an address or a word. So C texts turned one
into the other, added offsets to addresses, and kept Lean from counting references to them. Now each is a structure
with one word, and the rest is dropped as in D30. Six more texts are gone, and 12 are left: five loads, four stores,
and three that do nothing when they run. Of the three,

- `reply` ends a call with a word, and lets the memory go,
- `share` gives a core that only answers with a word a second reference to the memory, and
- `settle` ends that. It takes the answer, so that Lean cannot put a later store before the loads that the answer came
  from.

**The sums of addresses are proved.** Lean now adds the offset where a C text did. If the model said nothing of
addresses, a wrong sum would pass the proofs, and the trust would only have moved from C to Lean. So an `Input` says
in the model what is at each address, and its bytes are those from its own address on. A part of the input has the same
bytes at the same addresses and begins at another, and `bytes_inputFrom` proves which bytes that gives. For a part of the
output, `outputPart` says that byte `p` of the region is at the region's address and `p`. That is what the stores do.

- **The promises are stated for an input at address 0.** What they rest on is proved for every address, and the audit
  refuses a core that looks at one.
- **Another core gets the work area from its first word.** An offset there would need a C text, and nothing used one.
- **The types of the exported calls changed in C,** not in what they pass: an address is a `uint64_t`, and the
  checksum is one too. The registers are the same.
