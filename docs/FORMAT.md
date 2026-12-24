<!-- SPDX-License-Identifier: MIT -->
# What the RFCs leave open

The specification in [`lean/LeanGz/Spec/`](../lean/LeanGz/Spec/) gives every input exactly one
result. RFC 1951 and RFC 1952 do not, and real decoders differ. Each choice is below, beside
what zlib 1.3 does. `scripts/compare_zlib.py` asks both the same 29,121 questions from a
fixed seed. It finds six kinds of difference, marked **differs**, checks the cause of each,
and fails on any other.

## DEFLATE

| Question | Lean-gz | zlib |
|---|---|---|
| Code lengths that ask for too many words | refused | the same |
| An incomplete code | refused, except for the two sets of distance codes below | **differs** in one case: it also takes a literal/length code that is a single word of one bit. Such a block can only be empty |
| A single distance code of one bit | accepted (section 3.2.7). The other bit is a bad symbol | the same |
| No distance codes at all | accepted (section 3.2.7), for any HDIST. A match is a bad symbol | the same, but it asks for one more bit before it refuses the match. **Differs** only in the reason, at the end of the input |
| The code for the code lengths | must be complete | the same, but if all its lengths are 0 it reads on and refuses later. **Differs** only in the reason |
| No end-of-block code | refused, before any symbol is read | the same |
| HLIT for 287 or 288 codes | refused: section 3.2.7 allows 257 to 286 | the same |
| HDIST for 31 or 32 codes | accepted: section 3.2.7 allows 1 to 32, and section 3.3 says that a decoder must take the full range | **differs**: refused |
| Symbols 286 and 287, distance symbols 30 and 31 | they take part in building the codes. Reading one is a bad symbol | the same |
| A repeat of the previous length when there is none, or past the last length | bad code lengths | the same |
| A repeat from the literal lengths into the distance lengths | accepted, as section 3.2.7 says | the same |
| Symbol 284 with all five extra bits set | length 258. The RFC's table stops at 257 for this symbol | the same |
| A distance past the first byte of the output | refused. Each stream starts with no history | the same |
| Unused bits before a stored block or after the last block | ignored, whatever they are | the same |
| A stored block whose LEN and NLEN disagree | refused with its own reason, `badStoredLength` | the same |

## Gzip

| Question | Lean-gz | zlib |
|---|---|---|
| Reserved header flags | refused, as RFC 1952 requires | the same |
| The header checksum | checked if it is there. A wrong one is a bad header | the same |
| FTEXT, MTIME, XFL, OS, and what is in the extra field, name and comment | not looked at | the same |
| A header shorter than 10 bytes | truncated, whatever its bytes | **differs** only in the reason: the first bytes are checked as they come |
| A trailer shorter than 8 bytes | truncated | **differs** only in the reason: the CRC-32 is checked once 4 bytes are there |
| The order of the trailer's checks | CRC-32, then length | the same |
| The length field | compared modulo 2^32, and used for nothing else | the same |
| Bytes after the member | left alone. The answer says how many bytes the member took | the same |

## Which refusal

Decoding reads from the front and stops at the first reason it meets. Three rules settle what
that means:

- **Bits are asked for only when needed.** A code word is refused as soon as no word can match.
  It is truncated only if the input ends while one still can.
- **A match is all or nothing.** If its distance is too far, that is the reason. If it does not
  fit in the output, that is, and no part of it counts as written.
- **So is a stored block.** One that runs past the end of the input is truncated, even if it
  would not have fitted in the output.

The brief names nine refusals. The specification has ten: `badStoredLength` is new, because a
stored block's two lengths disagreeing is none of the nine.

## The pilot reads a part of the format

`inflateStored`, in `lean/LeanGz/Spec/Stored.lean`, is `inflate` with both compressed kinds of block
refused as `badBlockType`. `inflateStored_eq` proves that they answer the same unless the stream
reaches such a block. It goes with the pilot in step 5.
