-- SPDX-License-Identifier: MIT
import LeanGz
import LeanGzAudit.Roles

/-!
# Audit of the layout

Elaborating this file fails unless every module of `LeanGz` has a place in the layout that
`LeanGzAudit.Roles` describes and imports only what its role may. It reads the modules and their imports from
Lean's own environment.

* A `Spec` imports only `Spec` files, so a reader of a promise never needs the code or a proof.
* Nothing but a `Theorems` file imports a `Theorems` file.
* No unit imports a module that has not moved yet.
* No file is empty. One that has parts holds nothing itself and imports them all.

`LeanGzAudit.Compiled` checks that code is only in `Impl` files.
-/

namespace LeanGzAudit

open Lean Elab Command

/-- Whether a module of the first role may import one of the second. -/
def mayImport : Role → Role → Bool
  | .theorems, _ => true
  | _, .theorems => false
  | .spec, role => role == .spec
  | .impl, _ | .refinement, _ => true

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut wrong : Array String := #[]
  let mut checked : Nat := 0
  for h : i in [0:names.size] do
    let name := names[i]
    unless name.getRoot == `LeanGz do continue
    let data := env.header.moduleData[i]!
    let imported := data.imports.map (·.module)
    checked := checked + 1
    if name == `LeanGz then
      unless data.constNames.isEmpty do wrong := wrong.push s!"{name} may only import"
      continue
    let some role := roleOf? name
      | wrong := wrong.push s!"{name} is outside the layout"
        continue
    for other in imported do
      let some role' := roleOf? other | continue
      unless mayImport role role' do wrong := wrong.push s!"{name} may not import {other}"
      if isUnmoved other && !isUnmoved name then
        wrong := wrong.push s!"{name} imports {other}, which has not moved"
    let parts := names.filter fun n => n.getPrefix == name
    if parts.isEmpty then
      if data.constNames.isEmpty then wrong := wrong.push s!"{name} is empty"
    else
      unless data.constNames.isEmpty do wrong := wrong.push s!"{name} has parts, so it may only import"
      for part in parts do
        unless imported.contains part do wrong := wrong.push s!"{name} does not import its part {part}"
  for (name, _) in unmoved do
    unless names.contains name do wrong := wrong.push s!"{name} has moved: take it off the list"
  if checked < 2 then wrong := wrong.push "no modules found: the audit read nothing"
  unless wrong.isEmpty do
    throwError m!"layout audit failed:\n{"\n".intercalate wrong.toList}"
  logInfo m!"layout audit: {checked} modules in their places, {unmoved.length} of them not moved yet"

end LeanGzAudit
