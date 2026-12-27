-- SPDX-License-Identifier: MIT

/-!
# What a match copies

RFC 1951, section 3.2.3: a match may reach into the bytes that it copies itself.
-/

namespace LeanGz

/-- Appends `length` bytes, each a copy of the one `distance` before it. The two ranges may
overlap. -/
noncomputable def copyMatch (out : Array UInt8) (distance : Nat) : (length : Nat) → Array UInt8
  | 0 => out
  | length + 1 => copyMatch (out.push (out.getD (out.size - distance) 0)) distance length

end LeanGz
