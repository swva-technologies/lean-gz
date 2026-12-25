-- SPDX-License-Identifier: MIT
import Lean
import LeanGz
import LeanGzAudit.Consistent
import LeanGzAudit.Kept

/-!
# Audit

Elaborating this file fails unless all of this holds, read from Lean's own environment and
never from source text:

* **Axioms.** Every declaration in a `LeanGz` module, in `Kept` and in `Consistent` rests on
  `propext`, `Classical.choice` and `Quot.sound` at most. That rules out `sorry`, a stray `axiom` and
  `native_decide`.
* **Imports.** Everything a `LeanGz` module reaches is `Init`, `Std` or `LeanGz`.
* **Layers.** A specification imports only specifications, and the promises import only
  those. A module in no known layer is refused.
* **Kept promises.** A theorem in `Kept` that concludes a list of promises assumes nothing.
  If the list is about a core, what it is given is built from code in `LeanGz.Core`. So
  neither a promise taken as a hypothesis nor a stand-in for a core counts as kept.
* **Coverage.** Every file under `lean/LeanGz/` is a module this audit loaded.

It also reports which lists are kept and which are open. `scripts/check.sh` elaborates it
every time, since a cached build would not notice a new file that nothing imports.
-/

namespace LeanGzAudit

open Lean Elab Command

/-- The axioms a proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The layer of a `LeanGz` module, or `none` in no known layer. -/
def moduleLayer? : Name → Option Nat
  | `LeanGz => some 5
  | `LeanGz.Promises => some 1
  | n => match n.components with
    | `LeanGz :: `Spec :: _ => some 0
    | `LeanGz :: `Theorems :: _ => some 2
    | `LeanGz :: `Core :: _ => some 3
    | `LeanGz :: `Refinement :: _ => some 4
    | _ => none

/-- The module a source path under `root` names. -/
def moduleOfPath (root path : System.FilePath) : Name :=
  ((path.withExtension "").components.drop root.components.length).foldl
    (fun n c => .str n c) .anonymous

/-- What a statement is about, past everything it is stated for. -/
partial def subject : Expr → Name
  | .forallE _ _ b _ => subject b
  | .mdata _ e => subject e
  | e => e.getAppFn.constName?.getD .anonymous

/-- Whether a declaration is built from one in a `LeanGz.Core` module, looking through every
`LeanGz` declaration it uses. -/
partial def usesCore (env : Environment) (decl : Name) : StateM NameSet Bool := do
  if (← get).contains decl then return false
  modify (·.insert decl)
  let some idx := env.getModuleIdxFor? decl | return false
  let home := env.header.moduleNames[idx]!
  if (`LeanGz.Core).isPrefixOf home then return true
  unless home.getRoot == `LeanGz || home == `LeanGzAudit.Kept do return false
  let some value := (env.find? decl).bind (·.value?) | return false
  value.getUsedConstants.anyM (usesCore env)

/-- Whether an argument of a list of promises is built from a running core. -/
def isAboutCore (env : Environment) (type : Expr) : Bool :=
  let search : StateM NameSet Bool :=
    type.getAppArgs.anyM fun a => a.getUsedConstants.anyM (usesCore env)
  (search.run {}).1

/-- Every axiom that some declarations rest on. It reads the proofs themselves, and not the lists of
axioms that Lean keeps in compiled files. A name that is not in the environment counts as an axiom. -/
def axiomsOf (env : Environment) (decls : Array Name) : Array Name := Id.run do
  let mut waiting := decls
  let mut seen : NameSet := {}
  let mut found := #[]
  while !waiting.isEmpty do
    let decl := waiting.back!
    waiting := waiting.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl
      | found := found.push decl
        continue
    if info matches .axiomInfo _ then found := found.push decl
    waiting := waiting ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      waiting := waiting ++ value.getUsedConstants
    if let .inductInfo v := info then waiting := waiting ++ v.ctors
  return found

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules come after everything they import, so walking backwards meets every
  -- importer before what it imports.
  let mut reached : NameSet := {}
  let mut decls : Array Name := #[]
  let mut promised : Array Name := #[]
  let mut theorems : Array TheoremVal := #[]
  for i in (List.range names.size).reverse do
    let name := names[i]!
    let data := env.header.moduleData[i]!
    if name.getRoot == `LeanGzAudit then
      decls := decls ++ data.constNames
    if name == `LeanGzAudit.Kept then
      theorems := data.constNames.filterMap fun decl => match env.find? decl with
        | some (.thmInfo t) => some t
        | _ => none
    let mine := name.getRoot == `LeanGz
    unless mine || reached.contains name do continue
    for imp in data.imports do
      reached := reached.insert imp.module
    unless [`Init, `Std, `LeanGz].contains name.getRoot do
      violations := violations.push s!"{name} is reachable from LeanGz"
    unless mine do continue
    decls := decls ++ data.constNames
    if name == `LeanGz.Promises then
      promised := data.constNames.filter fun
        | .str _ s => s == "Promise"
        | _ => false
    let some layer := moduleLayer? name
      | violations := violations.push s!"{name} is in no known layer"
        continue
    for imp in data.imports do
      if let some l := moduleLayer? imp.module then
        if l > layer then
          violations := violations.push s!"{name} imports {imp.module} from a layer it may not"
  let mut kept : NameSet := {}
  for t in theorems do
    let about := subject t.type
    unless promised.contains about do continue
    let type := t.type.consumeMData
    if type.isForall then
      violations := violations.push s!"{t.name} concludes a promise from an assumption"
    else if type.isApp && !isAboutCore env type then
      violations := violations.push s!"{t.name} is not about a running core"
    else kept := kept.insert about
  -- One traversal shared by all declarations; only if it meets a forbidden axiom
  -- is each declaration asked on its own, to name the culprits.
  let clean := (axiomsOf env decls).all allowedAxioms.contains
  for decl in decls do
    if let some (.axiomInfo _) := env.find? decl then
      violations := violations.push s!"{decl} is an axiom declaration"
    unless clean do
      for ax in axiomsOf env #[decl] do
        unless allowedAxioms.contains ax do
          violations := violations.push s!"{decl} depends on {ax}"
  if promised.isEmpty then
    violations := violations.push "no promises found: the audit read nothing"
  let src : System.FilePath := "lean"
  for file in (← System.FilePath.walkDir (src / "LeanGz")).filter (·.extension == some "lean") do
    unless names.contains (moduleOfPath src file) do
      violations := violations.push s!"{file} is not imported from LeanGz.lean"
  unless violations.isEmpty do
    throwError m!"LeanGz audit failed:\n{"\n".intercalate violations.toList}"
  let (done, waiting) := promised.toList.partition kept.contains
  logInfo m!"LeanGz audit: {decls.size} declarations, standard axioms and imports only. \
    Lists of promises kept: {done}. Open: {waiting}"

end LeanGzAudit
