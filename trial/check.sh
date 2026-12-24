#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Checks the trial without Aeneas: the proof, and the translation against the Rust it is of.
# `translate.sh --check` checks that the translation is what Aeneas writes, and
# `../scripts/test_cores.py` counts instructions.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
export PATH="${ELAN_HOME:-${HOME}/.elan}/bin:${PATH}"
work="$(mktemp -d)"
trap 'rm -rf "${work}"' EXIT

(cd lean && lake build && lake env lean --run Answers.lean >"${work}/translation")
(cd rust-copy && cargo +1.94.1 run --quiet --locked --target-dir "${work}/target" \
  --example answers >"${work}/rust")
[ -s "${work}/rust" ]
diff "${work}/translation" "${work}/rust"
awk '{ cases += $3 } END { print cases " cases: the translation and the Rust agree" }' "${work}/rust"
