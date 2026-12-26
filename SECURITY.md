<!-- SPDX-License-Identifier: MIT -->
# Security policy

Lean-gz reads files that an attacker may have written, inside a virtual machine monitor.
Odo checks a file's SHA-256 before it uses what comes out, but the decoder does not rely on
that.

## Reporting a vulnerability

Please do not open a public issue. Use GitHub's "Report a vulnerability" on this
repository. Include the commit, a description, and a reproducer if you have one.

## In scope

- An input that makes a core read or write outside the memory it was given, answer something
  other than the specification says, or work longer than its stated bound.
- A promise in `lean/LeanGz/Promises.lean` or in a `Spec.lean` under `lean/LeanGz/` that does not mean what its comment says, or that
  holds only because its conditions cannot be met.
- A place where the specification accepts what the RFCs forbid, other than those that
  `docs/FORMAT.md` lists.
- A way past a gate: an axiom, a `sorry`, an outside dependency or `unsafe` code that it does
  not catch.
- A weakness in the build or CI.

A CRC-32 is not a signature. That someone can make a file with a chosen checksum is not a
flaw here.

## Supported versions

Only the latest version and `main`.
