#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Translates `rust-copy` to Lean with the release of Aeneas that the trial pins, which it
# fetches and checks. With `--check` it fails if `lean/Translated.lean` differs.
# Aeneas is a tool here only. Nothing of it is needed to build the Lean or the Rust.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
release="nightly-2026.12.24-e70d34e"
sum="f23699501b10209661fd5f21882d1d51f474cb82cee581a7829e5e7ebeff2607"
tools="${AENEAS_TOOLS:-${HOME}/.cache/lean-gz-aeneas/${release}}"
if [ ! -x "${tools}/aeneas" ]; then
  mkdir -p "${tools}"
  curl -fsSL -o "${tools}/release.tar.gz" \
    "https://github.com/AeneasVerif/aeneas/releases/download/${release}/aeneas-linux-x86_64.tar.gz"
  echo "${sum}  ${tools}/release.tar.gz" | sha256sum --check --quiet
  tar -xzf "${tools}/release.tar.gz" -C "${tools}" --no-same-owner
  rm "${tools}/release.tar.gz"
fi
# Charon reads Rust with a compiler of its own.
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src

work="$(mktemp -d)"
trap 'rm -rf "${work}"' EXIT
cd "${here}/rust-copy"
PATH="${tools}:${PATH}" CARGO_TARGET_DIR="${work}/target" \
  "${tools}/charon" cargo --preset=aeneas --dest-file "${work}/translated.llbc"
"${tools}/aeneas" -backend lean -no-progress-bar -warnings-as-errors \
  "${work}/translated.llbc" -dest "${work}/lean"
if [ "${1:-}" = "--check" ]; then
  diff "${work}/lean/Translated.lean" "${here}/lean/Translated.lean"
  echo "The committed translation is what Aeneas writes."
else
  cp "${work}/lean/Translated.lean" "${here}/lean/Translated.lean"
fi
