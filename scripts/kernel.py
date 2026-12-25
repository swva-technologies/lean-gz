#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fetches a real arm64 kernel, an `Image.gz`, and prints where it is.

It is the one that Ubuntu 24.04 was released with for the Raspberry Pi. It is not in this repository.
The package and the kernel in it are pinned by SHA-256, so what is fetched can only be these bytes.
"""

import hashlib
import pathlib
import sys
import time
import urllib.error
import urllib.request

from rust_tools import ROOT

PACKAGE = ("https://ports.ubuntu.com/ubuntu-ports/pool/main/l/linux-raspi/"
           "linux-image-6.8.0-1004-raspi_6.8.0-1004.4_arm64.deb")
PACKAGE_SHA256 = "1f0cfaf7579e6c3d134595599a45c7ab4d57f95a9ec5ab77ca15fd3e1f252838"
# The package does not compress its files, so the kernel is a run of the package's bytes.
START = 22_208
LENGTH = 10_674_016
KERNEL_SHA256 = "4edf881991697dde0f9a635badfa8e2d10890cfd25887de92439c00ecef424d8"
# What `gzip -dc` makes of it.
IMAGE_SHA256 = "6e445220872ebd0997f9fc2f4595f61896bd3c60c30b58a0d984ba5b182ae4b8"
KEPT = ROOT / ".lake/kernel/Image.gz"


def is_pinned(data, sha256):
    return hashlib.sha256(data).hexdigest() == sha256


def fetch():
    """The package's bytes. It tries a few times, since a network can fail."""
    for wait in (2, 8, 30, None):
        try:
            with urllib.request.urlopen(PACKAGE, timeout=60) as reply:
                return reply.read()
        except (urllib.error.URLError, OSError) as why:
            if wait is None:
                sys.exit(f"cannot fetch {PACKAGE}: {why}")
            time.sleep(wait)


def kernel():
    """The path of the kernel, fetched if it is not here yet."""
    if not (KEPT.exists() and is_pinned(KEPT.read_bytes(), KERNEL_SHA256)):
        package = fetch()
        if not is_pinned(package, PACKAGE_SHA256):
            sys.exit(f"{PACKAGE} is not the pinned package")
        data = package[START:START + LENGTH]
        if not is_pinned(data, KERNEL_SHA256):
            sys.exit("the kernel in the package is not the pinned one")
        KEPT.parent.mkdir(parents=True, exist_ok=True)
        KEPT.write_bytes(data)
    return KEPT


if __name__ == "__main__":
    print(pathlib.Path(kernel()))
