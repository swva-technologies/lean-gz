-- SPDX-License-Identifier: MIT
import Lean

/-!
# What each file of a unit is for

A unit is a directory of `lean/LeanGz/`, for one thing that is specified. It has up to four files:

* `Spec`: what the thing means and what is promised of it.
* `Impl`: the code that runs.
* `Refinement`: the proof that the code does what the specification says.
* `Theorems`: whatever else is proved of the thing. Nothing else rests on it.

A `Refinement` can be a directory. Then the file of that name only imports its parts.
The audits ask here for the role of a module.
-/

namespace LeanGzAudit

open Lean

/-- What a module holds. -/
inductive Role where
  /-- What a thing means, and what is promised of it. -/
  | spec
  /-- Code that runs. -/
  | impl
  /-- That the code does what the specification says. -/
  | refinement
  /-- Everything else that is proved. -/
  | theorems
  deriving BEq

/-- The modules that are still where they were before the units, each with the role it plays there. **This
list only gets shorter:** a pull request that moves a module takes it out, and none adds one. The audit of the
layout refuses an entry that names no module. -/
def unmoved : List (Name × Role) :=
  [(`LeanGz.Promises, .spec)] ++
  [`Codes, `Crc32, `Encode, `Gzip, `Inflate].map (fun n => (`LeanGz.Spec ++ n, .spec)) ++
  [`Codes, `Copy, `Crc32, `Gzip, `Inflate].map (fun n => (`LeanGz.Core ++ n, .impl)) ++
  [`Bits, `Blocks, `Codes, `CodesBuild, `Copy, `Crc32, `Dynamic, `Fold, `Gzip, `Header, `Inflate, `Matches,
    `Rounds, `SameCall, `State, `Symbols].map (fun n => (`LeanGz.Refinement ++ n, .theorems)) ++
  [`Capacity, `Codes, `Inflate, `RoundTrip].map (fun n => (`LeanGz.Theorems ++ n, .theorems))

/-- Whether a module is still where it was before the units. -/
def isUnmoved (module : Name) : Bool := (unmoved.lookup module).isSome

/-- The role of a module of `LeanGz`, or `none` if it is outside the layout. -/
def roleOf? (module : Name) : Option Role :=
  unmoved.lookup module <|> match module.components with
    | [`LeanGz, _, `Spec] => some .spec
    | [`LeanGz, _, `Impl] => some .impl
    | [`LeanGz, _, `Refinement] | [`LeanGz, _, `Refinement, _] => some .refinement
    | [`LeanGz, _, `Theorems] => some .theorems
    | _ => none

/-- The role of the module that a declaration comes from. -/
def roleOfDecl? (env : Environment) (decl : Name) : Option Role := do
  roleOf? env.header.moduleNames[← env.getModuleIdxFor? decl]!

end LeanGzAudit
