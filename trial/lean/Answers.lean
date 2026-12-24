-- SPDX-License-Identifier: MIT
import Translated

/-!
Runs the translation, and prints what each group of cases gives. The Rust program
`rust-copy/examples/answers.rs` prints the same of the Rust itself. `check.sh` compares them.
-/

open Aeneas.Std

/-- Sizes of the two slices: around no word, one, two and three. -/
def sizes : List Nat := [0, 1, 7, 8, 9, 16, 17, 25]

/-- Goes on with a sum over bytes. -/
def mix (sum byte : UInt64) : UInt64 := (sum ^^^ byte) * 0x100000001b3

/-- Offsets and counts for a slice of `n`, some past the end and some that overflow. -/
def numbers (n : Nat) : List Nat :=
  List.range (n + 3) ++ [2 ^ 63, 2 ^ 64 - 8, 2 ^ 64 - 1]

/-- A number as a `usize`. All of these fit. -/
def usize (n : Nat) : Usize := ⟨n % 2 ^ 64, Nat.mod_lt _ (by decide)⟩

/-- `n` different bytes from `first`. -/
def bytes (n first : Nat) : Slice U8 :=
  if h : n < 2 ^ 64 then ⟨(List.range n).map fun i => UInt8.ofNat (first + i), by simpa⟩
  else ⟨[], by decide⟩

/-- Prints a line for each pair of sizes. -/
def main : IO Unit := do
  for n in sizes do
    for c in sizes do
      let input := bytes n 1
      let output := bytes c 101
      let mut sum : UInt64 := 0
      let mut cases := 0
      for i in numbers n do
        for o in numbers c do
          for count in numbers (min n c) do
            cases := cases + 1
            match rust_copy.copy input output (usize i) (usize o) (usize count) with
            | some (.ok (good, after)) =>
              sum := mix sum (if good then 1 else 0)
              for byte in after.val do sum := mix sum byte.toUInt64
            | _ => throw (.userError "the translation panics or runs for ever")
      IO.println s!"{n} {c}: {cases} cases, {sum}"
