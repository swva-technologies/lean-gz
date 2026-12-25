# SPDX-License-Identifier: MIT
"""Makes the DEFLATE streams that `test_cores.py` measures, from fixed seeds."""

import os
import pathlib
import random
import struct
import sys
import zlib

from compare_zlib import LENGTH_ORDER, Writer, codes
from rust_tools import run

ALL = 2**64 - 1


def deflated(plain, level=9, strategy=zlib.Z_DEFAULT_STRATEGY):
    """What zlib makes of some bytes."""
    maker = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
    return maker.compress(plain) + maker.flush()


def stored(size, count):
    """So many stored blocks of one size, and the bytes in them."""
    plain = random.Random(size).randbytes(size)
    head = struct.pack("<BHH", 0, size, size ^ 0xFFFF)
    return (head + plain) * (count - 1) + b"\1" + head[1:] + plain, plain * count


def least_dynamic(out, last):
    """The shortest dynamic block we know: 94 bits, with no symbol but its end."""
    sent = [0] * 19
    sent[18], sent[0], sent[1] = 1, 2, 2
    words = codes(sent)
    out.number(last, 1)
    out.number(2, 2)
    out.number(0, 5)  # 257 literals and 1 distance.
    out.number(0, 5)
    out.number(14, 4)
    for symbol in LENGTH_ORDER[:18]:
        out.number(sent[symbol], 3)
    for repeat in (138, 117):  # No word for the first 255 symbols.
        out.word(words[18])
        out.number(repeat - 11, 7)
    for length in (1, 1, 0):
        out.word(words[length])
    out.number(1, 1)


def empty_blocks(count, fixed):
    """Blocks that hold nothing and need new tables each, with blocks of the fixed codes between
    them if `fixed` says so."""
    out = Writer()
    for i in range(count):
        if fixed:
            out.number(2, 10)  # Type 1, and the end of the block.
        least_dynamic(out, i == count - 1)
    return out.data()


def sources():
    """A mebibyte of the pinned Lean toolchain's own source text."""
    root = pathlib.Path(run(["lake", "env", "lean", "--print-prefix"]).strip()) / "src/lean/Init"
    return b"".join(path.read_bytes() for path in sorted(root.rglob("*.lean")))[:1 << 20]


def cases():
    """Each input: a name, the limit of a call, the stream and the bytes in it."""
    text = sources()
    noise = random.Random(1).randbytes(1 << 20)
    if kernel := os.environ.get("LEAN_GZ_KERNEL"):
        image = pathlib.Path(kernel).read_bytes()
        yield "an arm64 kernel", ALL, deflated(image), image
    yield "1 MiB of source text", ALL, deflated(text), text
    yield "the same, 4,096 bytes a call", 4096, deflated(text), text
    yield "the same, fixed codes", ALL, deflated(text, strategy=zlib.Z_FIXED), text
    yield "1 MiB of zeros", ALL, deflated(bytes(1 << 20)), bytes(1 << 20)
    yield "1 MiB of noise as literals", ALL, deflated(noise, strategy=zlib.Z_FIXED), noise
    for size, count in ((65535, 16), (1000, 1000), (8, 100000)):
        data, plain = stored(size, count)
        yield f"stored blocks of {size:,} bytes", ALL, data, plain
    yield "10,000 empty dynamic blocks", ALL, empty_blocks(10000, False), b""
    yield "the same, each after an empty fixed one", ALL, empty_blocks(10000, True), b""


def write(path):
    """Writes the cases for `src/measure.rs`: a name of 64 bytes, four numbers and the stream."""
    with open(path, "wb") as to:
        for name, limit, data, plain in cases():
            to.write(struct.pack("<64sQQQQ", name.encode(), limit, len(data), len(plain), zlib.crc32(plain)))
            to.write(data)


if __name__ == "__main__":
    write(sys.argv[1])
