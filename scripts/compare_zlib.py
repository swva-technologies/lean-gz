#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Asks the specification and Python's zlib the same questions, and explains each difference.

The seed is fixed, so every run asks the same questions. `docs/FORMAT.md` lists the differences.
"""

import collections
import os
import pathlib
import random
import subprocess
import sys
import zlib
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
ANSWERS = ROOT / ".lake/build/bin/answers"
SEED = 1951
ROOM = 1 << 20
LENGTH_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

# What zlib says, and the refusal that is the same thing here.
REASONS = {
    "invalid block type": "badBlockType",
    "invalid stored block lengths": "badStoredLength",
    "too many length or distance symbols": "badCodeLengths",
    "invalid code lengths set": "badCodeLengths",
    "invalid bit length repeat": "badCodeLengths",
    "invalid code -- missing end-of-block": "badCodeLengths",
    "invalid literal/lengths set": "badCodeLengths",
    "invalid distances set": "badCodeLengths",
    "invalid literal/length code": "badSymbol",
    "invalid distance code": "badSymbol",
    "invalid distance too far back": "distanceTooFar",
    "incorrect header check": "badHeader",
    "unknown compression method": "badHeader",
    "unknown header flags set": "badHeader",
    "header crc mismatch": "badHeader",
    "incorrect data check": "wrongChecksum",
    "incorrect length check": "wrongLength",
}

# The differences that `docs/FORMAT.md` explains. Each must turn up at least once.
ONE_LITERAL = "zlib takes a literal/length code of one word"
MANY_DISTANCES = "zlib refuses 31 or 32 distance codes"
NO_DISTANCES = "zlib wants one more bit before it refuses a match in a block without distances"
NO_LENGTH_CODE = "zlib reads on after a length code with no words, and refuses later"
SHORT_HEADER = "zlib checks the first bytes of a header shorter than 10 bytes"
SHORT_TRAILER = "zlib checks the checksum of a trailer shorter than 8 bytes"
DIFFERENCES = [ONE_LITERAL, MANY_DISTANCES, NO_DISTANCES, NO_LENGTH_CODE, SHORT_HEADER, SHORT_TRAILER]

Question = collections.namedtuple("Question", "what data kind capacity size one_literal", defaults=(ROOM, None, False))


def zlib_says(what, data):
    """`ok`, the input used and the bytes; or `refused`, the refusal, and zlib's own words."""
    decoder = zlib.decompressobj(wbits=31 if what == "gunzip" else -15)
    try:
        out = decoder.decompress(data)
    except zlib.error as error:
        words = str(error).split(": ", 1)[1]
        return "refused", REASONS[words], words
    if not decoder.eof:
        return "refused", "truncated", "it needs more input"
    return "ok", len(data) - len(decoder.unused_data), out


class Writer:
    """Writes bits as RFC 1951 packs them."""

    def __init__(self):
        self.bits = []

    def number(self, value, width):
        self.bits += [value >> i & 1 for i in range(width)]

    def word(self, code):
        value, width = code
        self.bits += [value >> i & 1 for i in reversed(range(width))]

    def data(self):
        bits = self.bits + [0] * (-len(self.bits) % 8)
        return bytes(sum(b << i for i, b in enumerate(bits[at:at + 8])) for at in range(0, len(bits), 8))


def codes(lengths):
    """Each symbol's word, by section 3.2.2 of RFC 1951, for lengths that may be wrong."""
    code, first = 0, {}
    for width in range(1, 16):
        code = code + (lengths.count(width - 1) if width > 1 else 0) << 1
        first[width] = code
    words = {}
    for symbol, width in enumerate(lengths):
        if width:
            words[symbol] = first[width] & (1 << width) - 1, width
            first[width] += 1
    return words


def lengths_of(rng, symbols, longest, must=()):
    """Lengths of a complete code for some of the symbols."""
    count = rng.randint(max(2, len(must)), min(symbols, rng.choice([2, 5, 20, symbols])) if symbols > 2 else 2)
    leaves = [1, 1]
    while len(leaves) < count:
        short = [i for i, width in enumerate(leaves) if width < longest]
        leaves[(at := rng.choice(short))] += 1
        leaves.append(leaves[at])
    rng.shuffle(leaves)
    others = [s for s in range(symbols) if s not in must]
    chosen = list(must) + rng.sample(others, count - len(must))
    result = [0] * symbols
    for symbol, width in zip(chosen, leaves):
        result[symbol] = width
    return result


def spoil(rng, lengths, longest):
    """The same lengths, or one that is wrong, or few."""
    lengths = list(lengths)
    choice = rng.randrange(10)
    if choice == 0:
        lengths[rng.randrange(len(lengths))] = rng.randint(0, longest)
    elif choice == 1:
        lengths = [0] * len(lengths)
    elif choice == 2:
        lengths = [0] * len(lengths)
        lengths[rng.randrange(len(lengths))] = rng.choice([1, 1, 1, 2])
    return lengths


def dynamic_block(rng):
    """A dynamic block, right or wrong in one of many ways, and whether its literal/length
    code is a single word of one bit."""
    literals = rng.choice([257, 258, 270, 286, 286, 286, 287, 288])
    distances = rng.choice([1, 2, 10, 30, 30, 30, 31, 32])
    first = lengths_of(rng, literals, 15, must=(256,))
    if rng.randrange(8) == 0:
        first = [0] * literals
        first[256 if rng.randrange(4) else rng.randrange(literals)] = 1
    elif rng.randrange(4) == 0:
        first = spoil(rng, first, 15)
    second = spoil(rng, lengths_of(rng, distances, 15) if distances > 1 else [rng.choice([0, 1, 1, 2])], 15)
    out = Writer()
    out.number(1, 1)
    out.number(2, 2)
    out.number(literals - 257, 5)
    out.number(distances - 1, 5)
    lengths = [4] * 13 + [5] * 6
    rng.shuffle(lengths)
    if rng.randrange(20) == 0:
        lengths = spoil(rng, lengths, 7)
    out.number(15, 4)
    for symbol in LENGTH_ORDER:
        out.number(lengths[symbol], 3)
    words, both, at, sent = codes(lengths), first + second, 0, []
    while at < len(both):
        run = 1
        while at + run < len(both) and both[at + run] == both[at]:
            run += 1
        if rng.randrange(100) == 0:
            run += rng.randint(1, 100)
        if both[at] == 0 and run >= 11:
            symbol, width, least, most = 18, 7, 11, 138
        elif both[at] == 0 and run >= 3:
            symbol, width, least, most = 17, 3, 3, 10
        elif run >= 3 and (at > 0 and both[at - 1] == both[at] or at == 0 and rng.randrange(20) == 0):
            symbol, width, least, most = 16, 2, 3, 6
        else:
            symbol, width, least, most = both[at], 0, 1, 1
        count = min(run, most)
        if symbol in words:
            out.word(words[symbol])
        out.number(count - least, width)
        sent += [both[at]] * count
        at += count
    literal_words, distance_words = codes(first), codes(second)
    for _ in range(rng.randrange(60)):
        symbol = rng.choice(list(literal_words) or [0])
        if symbol != 256 and symbol in literal_words:
            out.word(literal_words[symbol])
            if symbol > 256:
                width = 0 if symbol < 265 or symbol > 284 else (symbol - 261) // 4
                out.number(rng.getrandbits(8) & (1 << width) - 1, width)
                if not distance_words and len(out.bits) % 8 == 0:
                    return out.data(), False
                symbol = min(distance_words, default=0) if rng.randrange(5) else rng.choice(list(distance_words) or [0])
                if symbol in distance_words:
                    out.word(distance_words[symbol])
                    width = max(0, symbol // 2 - 1)
                    out.number(0 if rng.randrange(5) else rng.getrandbits(14) & (1 << width) - 1, width)
    if rng.randrange(10) and 256 in literal_words:
        out.word(literal_words[256])
    for _ in range(rng.randrange(30) if rng.randrange(2) else 0):
        out.number(rng.getrandbits(1), 1)
    return out.data(), sent[256] == 1 and sum(sent[:literals]) == 1


def every_match(rng):
    """Every length and distance symbol, at both ends of its extra bits and between, after
    enough stored bytes for the greatest distance."""
    out = Writer()
    out.number(0, 8)
    out.number(0x7FFF8000, 32)
    for byte in rng.randbytes(0x8000):
        out.number(byte, 8)
    out.number(1, 1)
    out.number(1, 2)
    literal_words = codes([8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
    for step in range(3 * 30):
        length, distance = 257 + step % 29, step % 30
        for symbol, word, width in (
            (length, literal_words[length], 0 if length < 265 or length > 284 else (length - 261) // 4),
            (distance, (distance, 5), max(0, distance // 2 - 1)),
        ):
            out.word(word)
            out.number([0, (1 << width) - 1, rng.getrandbits(13) & (1 << width) - 1][step // 30], width)
    out.word(literal_words[256])
    return out.data()


def text(rng, most):
    """Bytes of one of several textures."""
    size = rng.randrange(most)
    kind = rng.randrange(4)
    if kind == 0:
        return rng.randbytes(size)
    if kind == 1:
        return bytes(rng.choice(b"aaaabbbccdefgh ") for _ in range(size))
    if kind == 2:
        return (rng.randbytes(rng.randint(1, 40)) * size)[:size]
    return b"".join(rng.choice([b"the ", b"quick ", b"brown ", b"fox\n", b"\0\0\0"]) for _ in range(size // 5))


def deflated(rng, plain):
    """A stream that zlib makes of some bytes, in any of its ways."""
    strategy = rng.choice([zlib.Z_DEFAULT_STRATEGY, zlib.Z_FILTERED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE, zlib.Z_FIXED])
    maker = zlib.compressobj(rng.choice([0, 1, 6, 9]), zlib.DEFLATED, -15, rng.choice([1, 8]), strategy)
    cut = rng.randint(0, len(plain))
    flush = rng.choice([zlib.Z_NO_FLUSH, zlib.Z_SYNC_FLUSH, zlib.Z_FULL_FLUSH, zlib.Z_BLOCK, zlib.Z_PARTIAL_FLUSH])
    return maker.compress(plain[:cut]) + maker.flush(flush) + maker.compress(plain[cut:]) + maker.flush()


def member(rng, plain):
    """A gzip member with any of the optional fields, now and then with one wrong."""
    flags = rng.randrange(32)
    if rng.randrange(20) == 0:
        flags |= 1 << rng.randint(5, 7)
    head = bytes([0x1F, 0x8B, 8, flags]) + rng.randbytes(6)
    if flags & 4:
        extra = rng.randbytes(rng.randrange(20))
        head += len(extra).to_bytes(2, "little") + extra
    for bit in (8, 16):
        if flags & bit:
            head += rng.randbytes(rng.randrange(12)).replace(b"\0", b"x") + b"\0"
    if flags & 2:
        head += (zlib.crc32(head) & 0xFFFF ^ (rng.randrange(20) == 0)).to_bytes(2, "little")
    check = zlib.crc32(plain) ^ (rng.randrange(20) == 0)
    size = len(plain) ^ (rng.randrange(20) == 0) << 31
    return head + deflated(rng, plain) + check.to_bytes(4, "little") + size.to_bytes(4, "little")


def flipped(rng, data):
    """The same bytes with up to four bits changed."""
    data = bytearray(data)
    for _ in range(rng.randint(1, 4) if data else 0):
        data[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
    return bytes(data)


def questions(rng):
    """Every question, by kind."""
    for _ in range(600):
        plain = text(rng, 1500)
        for what, data in (("inflate", deflated(rng, plain)), ("gunzip", member(rng, plain))):
            yield Question(what, data + rng.randbytes(rng.choice([0, 0, 1, 9])), "made by zlib")
            yield Question(what, data, "with little room", rng.randint(0, len(plain) + 2), len(plain))
            for _ in range(4):
                yield Question(what, flipped(rng, data), "with bits flipped")
    for _ in range(30):
        plain = text(rng, 100)
        for what, data in (("inflate", deflated(rng, plain)), ("gunzip", member(rng, plain))):
            for size in range(len(data)):
                yield Question(what, data[:size], "cut short")
    for _ in range(12000):
        data, one = dynamic_block(rng)
        yield Question("inflate", data, "with a dynamic block built here", one_literal=one)
    for _ in range(3000):
        yield Question("inflate", bytes([rng.getrandbits(5) << 3 | rng.choice([1, 2, 3, 4, 5])]) + rng.randbytes(rng.randrange(200)), "random")
        yield Question("gunzip", bytes([0x1F, 0x8B, 8][:rng.choice([1, 2, 3, 3, 3])]) + rng.randbytes(rng.randrange(40)), "random")
    for _ in range(300):
        yield Question("crc32", text(rng, 500), "for a checksum")
    for _ in range(5):
        yield Question("inflate", every_match(rng), "with every length and distance")
    # A stored block of the greatest size, and matches at the greatest distance and length.
    plain = rng.randbytes(32768)
    for data in (rng.randbytes(65535), plain + plain[:300], bytes(70000)):
        for level in (0, 9):
            maker = zlib.compressobj(level, zlib.DEFLATED, -15)
            yield Question("inflate", maker.compress(data) + maker.flush(), "large")


def many_distances(question, theirs):
    """Whether zlib refused the first block for 31 or 32 distance codes. It has the same words for
    more than 286 literal/length codes, which the specification must refuse too."""
    if question.what != "inflate" or theirs[2] != "too many length or distance symbols":
        return False
    header = int.from_bytes(question.data[:2], "little")
    return header >> 1 & 3 == 2 and (header >> 3 & 31) + 257 <= 286 and (header >> 8 & 31) + 1 > 30


def explain(question, ours, theirs):
    """The known difference that this is, or `None` if it is not one. Each has its own evidence."""
    data = question.data
    ours, why = ours[0], ours[1]
    if ours != "refused":
        return MANY_DISTANCES if many_distances(question, theirs) else None
    if why == "badCodeLengths" and question.one_literal:
        return ONE_LITERAL
    if many_distances(question, theirs):
        return MANY_DISTANCES
    if why == "badCodeLengths" and theirs[1] == "truncated":
        # Its 14 + 57 bits at most are all zero from bit 17 on. With enough input zlib refuses it.
        empty = int.from_bytes(data, "little") >> 17 & (1 << 3 * ((data[1] >> 5 | data[2] << 3 & 8) + 4)) - 1 == 0
        longer = zlib_says(question.what, data + bytes(80))
        return NO_LENGTH_CODE if empty and longer[1] == "badCodeLengths" else None
    if why == "badSymbol" and theirs[1] == "truncated":
        longer = zlib_says(question.what, data + bytes(8))
        return NO_DISTANCES if longer[2] == "invalid distance code" else None
    if question.what == "gunzip" and why == "truncated":
        if theirs[1] == "badHeader" and len(data) < 10:
            return SHORT_HEADER
        if theirs[1] == "wrongChecksum":
            longer = zlib_says(question.what, data + bytes(8))
            return SHORT_TRAILER if longer[1] == "wrongChecksum" else None
    return None


def expected(question):
    """What zlib says, in the words of the specification's answers."""
    if question.what == "crc32":
        return ("ok", zlib.crc32(question.data), "")
    said = zlib_says(question.what, question.data)
    # Room runs out before the trailer is looked at.
    if (said[0] == "ok" or said[1] in ("wrongChecksum", "wrongLength")) and (question.size or 0) > question.capacity:
        return ("refused", "outputFull", "more bytes than there is room for")
    return said


def ask(batch):
    """The specification's answers to some questions."""
    lines = "".join(f"{q.what} {q.capacity} {q.data.hex() or '-'}\n" for q in batch)
    done = subprocess.run([ANSWERS], input=lines, capture_output=True, text=True, check=True)
    answers = []
    for question, line in zip(batch, done.stdout.splitlines(), strict=True):
        words = line.split(" ")
        if question.what == "crc32":
            answers.append(("ok", int(words[0]), ""))
        elif words[0] == "ok":
            answers.append(("ok", int(words[1]), b"" if words[2] == "-" else bytes.fromhex(words[2])))
        else:
            answers.append(("refused", words[1], ""))
    return answers


def main():
    asked = list(questions(random.Random(SEED)))
    workers = os.cpu_count() or 1
    batches = [asked[i::workers * 4] for i in range(workers * 4)]
    kinds, outcomes, known, wrong = (collections.Counter() for _ in range(4))
    with ThreadPoolExecutor(workers) as pool:
        for batch, answers in zip(batches, pool.map(ask, batches)):
            for question, ours in zip(batch, answers):
                theirs = expected(question)
                kinds[question.kind] += 1
                outcomes[ours[1] if ours[0] == "refused" else "accepted"] += 1
                if ours[:2] == theirs[:2] and (ours[0] == "refused" or ours[2] == theirs[2]):
                    continue
                why = explain(question, ours, theirs)
                if why is not None:
                    known[why] += 1
                    continue
                wrong[question.kind] += 1
                if wrong.total() <= 5:
                    print(f"UNEXPLAINED {question.what}, {question.kind}: {question.data.hex()[:400]}\n"
                          f"  specification: {ours[:2]}\n  zlib: {theirs[:2]} {theirs[2] if theirs[0] == 'refused' else ''}",
                          file=sys.stderr)
    print(f"compare_zlib: {len(asked)} questions, zlib {zlib.ZLIB_RUNTIME_VERSION}")
    for title, counter in (("asked", kinds), ("answered", outcomes), ("explained", known)):
        for name, count in counter.most_common():
            print(f"  {title}: {count:6} {name}")
    missing = [name for name in DIFFERENCES if not known[name]]
    for name in missing:
        print(f"never seen: {name}", file=sys.stderr)
    print(f"compare_zlib: {wrong.total()} unexplained differences")
    return 1 if wrong or missing else 0


if __name__ == "__main__":
    sys.exit(main())
