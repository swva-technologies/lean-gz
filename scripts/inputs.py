# SPDX-License-Identifier: MIT
"""Makes the inputs of `test_cores.py` from fixed seeds: the DEFLATE streams and gzip members that it
measures, and those of real files that are changed before they are decoded."""

import pathlib
import random
import struct
import sys
import zlib

import kernel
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


def literals(plain):
    """One block with a word of the fixed codes for each byte."""
    words = codes([8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
    # The first bit of a word goes lowest, so each word is turned round once.
    turned = [(int(f"{value:0{width}b}"[::-1], 2), width) for value, width in (words[s] for s in range(256))]
    out, held, count = bytearray(), 3, 3  # The last block, of type 1.
    for byte in plain:
        value, width = turned[byte]
        held |= value << count
        count += width
        while count >= 8:
            out.append(held & 0xFF)
            held >>= 8
            count -= 8
    # The end of the block is seven zeros.
    return bytes(out) + held.to_bytes(2, "little")[:(count + 14) // 8]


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


def toolchain(where, suffix):
    """A mebibyte of the pinned Lean toolchain's own files."""
    root = pathlib.Path(run(["lake", "env", "lean", "--print-prefix"]).strip()) / where / "Init"
    return b"".join(path.read_bytes() for path in sorted(root.rglob(f"*{suffix}")))[:1 << 20]


def member(stream, plain, flags=0, rng=None):
    """A gzip member with a stream in it, and the optional fields that the flags name."""
    header = struct.pack("<BBBBIBB", 0x1f, 0x8b, 8, flags, 0, 0, 255)
    if flags & 4:
        extra = rng.randbytes(rng.randint(0, 60))
        header += struct.pack("<H", len(extra)) + extra
    for flag, text in ((8, b"a name"), (16, b"a remark")):
        if flags & flag:
            header += text + b"\0"
    if flags & 2:
        header += struct.pack("<H", zlib.crc32(header) & 0xFFFF)
    return header + stream + struct.pack("<II", zlib.crc32(plain), len(plain) & 0xFFFFFFFF)


def real_kernel():
    """A real arm64 kernel: the `Image.gz`, the DEFLATE stream in it, and what it unpacks to."""
    packed = kernel.kernel().read_bytes()
    if packed[3] != 0:
        sys.exit("the kernel's header has optional fields")
    stream = packed[10:-8]
    image = zlib.decompress(stream, wbits=-15)
    if not kernel.is_pinned(image, kernel.IMAGE_SHA256):
        sys.exit("zlib does not unpack the kernel to the pinned bytes")
    return packed, stream, image


def cases():
    """Each input: a name, whether it is a gzip member, the limit of a call, the input and what is in it."""
    packed, stream, image = real_kernel()
    yield "an arm64 kernel, Image.gz", True, ALL, packed, image
    yield "the same, 65,536 bytes a call", True, 65536, packed, image
    yield "a small gzip member of 200 bytes", True, ALL, member(deflated(image[:200]), image[:200]), image[:200]
    yield "an arm64 kernel, its DEFLATE stream", False, ALL, stream, image
    for name, limit, data, plain in made():
        yield name, False, limit, data, plain


def made():
    """DEFLATE streams: a name, the limit of a call, the stream and the bytes in it."""
    text = toolchain("src/lean", ".lean")
    noise = random.Random(1).randbytes(1 << 20)
    yield "1 MiB of source text", ALL, deflated(text), text
    yield "the same, 4,096 bytes a call", 4096, deflated(text), text
    yield "the same, fixed codes", ALL, deflated(text, strategy=zlib.Z_FIXED), text
    yield "1 MiB of zeros", ALL, deflated(bytes(1 << 20)), bytes(1 << 20)
    yield "1 MiB of noise, which zlib stores", ALL, deflated(noise), noise
    yield "1 MiB of noise as literals", ALL, literals(noise), noise
    for size, count in ((65535, 16), (1000, 1000), (8, 100000)):
        data, plain = stored(size, count)
        yield f"stored blocks of {size:,} bytes", ALL, data, plain
    yield "10,000 empty dynamic blocks", ALL, empty_blocks(10000, False), b""
    yield "the same, each after an empty fixed one", ALL, empty_blocks(10000, True), b""


def real():
    """What zlib makes, in several ways, of pieces of real files: the streams, and the bytes in them."""
    rng = random.Random(1952)
    files = [toolchain("src/lean", ".lean"), toolchain("lib/lean", ".olean"), real_kernel()[2]]
    for i in range(240):
        data = files[i % len(files)]
        at = rng.randrange(len(data) - 3000)
        strategy = rng.choice([zlib.Z_DEFAULT_STRATEGY] * 4 + [zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE, zlib.Z_FIXED])
        plain = data[at:at + rng.randint(1, 3000)]
        yield deflated(plain, rng.choice([1, 6, 9]), strategy), plain


def write_real(streams, members):
    """Writes the streams for `lean/Vectors.lean`, one on each line, and gzip members that hold them."""
    rng = random.Random(1950)
    pairs = list(real())
    pathlib.Path(streams).write_text("".join(f"{stream.hex()}\n" for stream, _ in pairs))
    pathlib.Path(members).write_text(
        "".join(f"{member(*pair, rng.randrange(32), rng).hex()}\n" for pair in pairs))


def write(path):
    """Writes the cases for `src/measure.rs`: a name of 64 bytes, five numbers and the input."""
    with open(path, "wb") as to:
        for name, is_gzip, limit, data, plain in cases():
            to.write(struct.pack("<64sQQQQQ", name.encode(), is_gzip, limit, len(data), len(plain),
                                 zlib.crc32(plain)))
            to.write(data)
