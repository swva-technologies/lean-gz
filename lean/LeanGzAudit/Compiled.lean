-- SPDX-License-Identifier: MIT
import Lean
import LeanGz
import LeanGzAudit.Roles

/-!
# Audit of what the cores compile to

Elaborating this file fails unless every function that an exported core can reach is
compiled to machine-word arithmetic, loads and stores of the caller's memory, and calls
to other such functions. It reads the form Lean's compiler turns into C, which names
every allocation, closure, boxed value and change of a reference count. None is
allowed, and anything this file does not recognise is refused:

* **No allocation, no second reference.** So a store in place is what Lean says it is, and
  a core cannot make an `Output` of its own.
* **No constant.** Lean computes one in a module initialiser. That never runs in a linked
  core, which would read 0.
* **No recursion but the two shared loops.** `LeanGz.Core.loop` and `wideLoop` count their rounds, so no work
  that grows with the input escapes the count.
* **No use of memory that is lent.** While another core works on part of a memory, its owner does
  not touch it. So the two addresses act as one owner, as the model says.

It starts from the exported functions, since nothing else is linked: the build links
each core by itself and drops the rest.

It also fails if anything outside an `Impl` file has code, whether or not a core reaches it. So what runs
is where a reader looks for it, and a specification or a proof is never run by mistake.
-/

namespace LeanGzAudit

open LeanGz
open Lean Elab Command IR

/-- Why an expression may not be in a core, if it may not. -/
def refusedExpr? (allowed : Name → Bool) : IR.Expr → Option String
  | .fap f _ => if allowed f then none else some s!"calls {f}"
  | .lit (.num _) => none
  | .lit (.str _) => some "holds a string"
  | .ctor .. | .reuse .. => some "builds an object"
  | .reset .. | .isShared _ => some "asks for a reference count"
  | .proj .. | .uproj .. | .sproj .. => some "reads a field of an object"
  | .pap .. => some "builds a closure"
  | .ap .. => some "calls a closure"
  | .box .. | .unbox _ => some "boxes a value"

/-- Everything a function's body may not contain but does. -/
partial def refusedIn (allowed : Name → Bool) : FnBody → List String
  | .vdecl _ _ e b => (refusedExpr? allowed e).toList ++ refusedIn allowed b
  | .jdecl _ _ v b => refusedIn allowed v ++ refusedIn allowed b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => refusedIn allowed b
  | .ret _ | .jmp .. | .unreachable => []
  | .inc .. | .dec .. | .del .. => ["changes a reference count"]
  | .set .. | .setTag .. | .uset .. | .sset .. => ["writes to an object"]

/-- The functions a body calls. -/
partial def callsIn : FnBody → List Name
  | .vdecl _ _ (.fap f _) b => f :: callsIn b
  | .vdecl _ _ _ b => callsIn b
  | .jdecl _ _ v b => callsIn v ++ callsIn b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => callsIn b
  | _ => []

/-- The machine-word operations a core may use. Conversions to and from unbounded
numbers are left out, because a large one is an object. A quotient or remainder is C's
own, after a test for zero. -/
def wordOperations : List Name :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div, ``UInt64.mod,
   ``UInt64.land, ``UInt64.lor, ``UInt64.xor, ``UInt64.shiftLeft, ``UInt64.shiftRight,
   ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe]

/-- A private definition of the memory's module. -/
def lending (name : Name) : Name :=
  mkPrivateNameCore `LeanGz.Memory.Impl (``Core.Mem ++ name)

/-- What lends a memory. -/
def lend : Name := lending `lend

/-- What gives a memory back. -/
def backs : List Name := [lending `backInput, lending `backOutput]

/-- The trusted loads and stores, and those that do nothing when they run. -/
def primitives : List Name :=
  [``Core.Mem.noteInput, ``Core.Mem.noteOutput, ``Core.Mem.noteWork, ``Core.Mem.inputByte,
   ``Core.Mem.inputWord, ``Core.Mem.outputByte, ``Core.Mem.outputWord, ``Core.Mem.workWord,
   ``Core.Mem.putByte, ``Core.Mem.putHalf, ``Core.Mem.putWord, ``Core.Mem.setWork,
   ``Core.Mem.tick, ``Core.Mem.after, ``Core.Mem.reply, ``Core.Reply.after,
   lend, lending `inputPart, lending `outputPart, lending `word] ++ backs

/-- Whether a value is one of some arguments. -/
def isAmong (x : VarId) (arguments : Array Arg) : Bool :=
  arguments.any fun
    | .var y => y == x
    | .erased => false

/-- What is wrong with how a body lends memory. From the point where a value is lent to where it
is given back, only calls may come that do not name it, and nothing else may be lent. -/
partial def lentIn (lent : Option VarId) : FnBody → List String
  | .vdecl _ _ (.fap f arguments) b =>
    match lent with
    | none =>
      if f == lend then
        -- After the three sizes comes the memory.
        match arguments[3]? with
        | some (Arg.var m) => lentIn (some m) b
        | _ => ["lends what this audit cannot name"]
      else (if backs.contains f then ["gives back what was not lent"] else []) ++ lentIn none b
    | some m =>
      if backs.contains f && isAmong m arguments then lentIn none b
      else if f == lend || backs.contains f || isAmong m arguments then
        ["uses memory while it is lent"]
      else lentIn lent b
  | .vdecl _ _ (.lit _) b => lentIn lent b
  | b => if lent.isSome then ["does more than call while memory is lent"] else
    match b with
    | .vdecl _ _ _ b => lentIn none b
    | .jdecl _ _ v b => lentIn none v ++ lentIn none b
    | .case _ _ _ alts => alts.toList.flatMap fun
      | .ctor _ b | .default b => lentIn none b
    | _ => []

/-- The functions a compiled one calls that are neither of these. -/
def calls (env : Environment) (f : Name) : List Name :=
  match findEnvDecl env f with
  | some (.fdecl (body := b) ..) =>
    (callsIn b).eraseDups.filter fun g => !(wordOperations ++ primitives).contains g
  | _ => []

/-- Everything reachable from some functions by calls. -/
partial def reach (env : Environment) (from_ : List Name) (seen : NameSet := {}) : NameSet :=
  from_.foldl (fun seen f =>
    if seen.contains f then seen else reach env (calls env f) (seen.insert f)) seen

/-- A name Lean gives to a shared loop with one core's round built in. -/
def isSharedLoop : Name → Bool
  | .str f s => s.startsWith "_at_" || s.startsWith "spec_" || s == "_redArg" ||
      f == `LeanGz.Core && (s == "loop" || s == "wideLoop") || isSharedLoop f
  | .num f _ => isSharedLoop f
  | .anonymous => false

/-- What is wrong with the compiled functions reachable from some functions. -/
def judge (env : Environment) (exported : List Name) : Nat × List String :=
  let core := reach env exported
  let allowed := fun f : Name => core.contains f || (wordOperations ++ primitives).contains f
  let wrong := core.toList.flatMap fun f =>
    let shape := match findEnvDecl env f with
      | some (.fdecl (xs := xs) (body := b) ..) =>
        (if xs.isEmpty then ["is a constant, set only by Lean's initialiser"] else []) ++
          refusedIn allowed b ++ lentIn none b
      | some (.extern ..) => ["is an unknown primitive"]
      | none => ["has no compiled form"]
    let again := (reach env (calls env f)).contains f &&
      !(((``Core.loop).isPrefixOf f || (``Core.wideLoop).isPrefixOf f) && isSharedLoop f)
    (shape ++ if again then ["recurses, but not by a shared loop"] else []).map (s!"{f} {·}")
  (core.size, wrong)

/-- Builds a list cell. -/
def plantedCell (x : UInt64) : List UInt64 := [x]

/-- Keeps a second reference to the memory it changes. -/
def plantedShare {n c w : UInt64} (m : Core.Mem n c w) : Core.Mem n c w × Core.Mem n c w :=
  (m, m.tick)

/-- Reads the memory other than by a load. -/
def plantedPeek {n c w : UInt64} (m : Core.Mem n c w) : List Access := m.log

/-- Makes an output address of its own. -/
def plantedOutput {n c w : UInt64} (m : Core.Mem n c w) (h : 1 ≤ c.toNat) : Core.Mem n c w :=
  m.putByte ⟨#[]⟩ 0 0 (by simpa using h)

/-- Reads back the word of a reply, whose place in memory is no object. -/
def plantedReply {n c w : UInt64} (r : Core.Reply n c w) : UInt64 := r.value

/-- Counts without bound. -/
def plantedCount (x : UInt64) : Nat := x.toNat

/-- A table that Lean fills when a program starts. -/
def plantedTable : UInt64 := (List.range 9).foldl (fun a b => a * 3 + b.toUInt64) 1

/-- Uses it. -/
def plantedConstant (x : UInt64) : UInt64 := x + plantedTable

/-- Goes round without counting. -/
def plantedRecursion {n c : UInt64} (m : Core.Mem n c 1) (x : UInt64) : Core.Mem n c 1 :=
  if _h : x = 0 then m else plantedRecursion (m.setWork 0 x (by decide)) (x / 2)
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- Loads a word of a memory in the middle of lending it. -/
def plantedLent {n c : UInt64} (m : Core.Mem n c 2) (t : @& Core.Input n) : Core.Mem n c 2 :=
  let m := m.noteWork 0 (by decide)
  m.lendInput t 0 0 0 1 1 (Nat.zero_le _) (Nat.zero_le _) (by decide) fun _ lent =>
    lent.setWork 0 (m.workWord 0 rfl) (by decide)

/-- Lends a memory, and chooses before it is given back. -/
def plantedChoice {n c : UInt64} (m : Core.Mem n c 2) (t : @& Core.Input n) (x : UInt64) : Core.Mem n c 2 :=
  m.lendInput t 0 0 0 1 1 (Nat.zero_le _) (Nat.zero_le _) (by decide) fun _ lent =>
    if x = 0 then lent else lent.setWork 0 x (by decide)

-- The audit refuses each planted function for its own reason, so it can refuse.
run_cmd do
  let env ← getEnv
  let planted := [(``plantedCell, "builds an object"), (``plantedShare, "reference count"),
    (``plantedPeek, "reads a field"),
    (``plantedReply, "reads a field"), (``plantedOutput, "unknown primitive"), (``plantedCount, "unknown primitive"),
    (``plantedConstant, "is a constant"), (``plantedRecursion, "recurses"),
    (``plantedLent, "uses memory while it is lent"), (``plantedChoice, "does more than call")]
  for (f, why) in planted do
    unless (judge env [f]).2.any fun said => (said.splitOn why).length > 1 do
      throwError m!"the audit does not refuse {f}: {(judge env [f]).2}"
  logInfo m!"compiled-core audit: {planted.length} planted functions refused"

run_cmd do
  let env ← getEnv
  let mut exported : List Name := []
  for h : i in [0:env.header.moduleNames.size] do
    if (`LeanGz).isPrefixOf env.header.moduleNames[i] then
      for decl in env.header.moduleData[i]!.constNames do
        if isExport env decl then exported := decl :: exported
  if exported.isEmpty then throwError "no exported core found: the audit read nothing"
  let (size, wrong) := judge env exported
  unless wrong.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate wrong}"
  logInfo m!"compiled-core audit: {exported.length} exported calls reach {size} functions, \
    with no allocation, no reference count and no loop but the two shared ones"

/-- Whether Lean makes this code by itself for a type, a tactic or a proof about a `match`, wherever
that stands: a field, a choice between constructors, or an instance that the type derives. Nobody
wrote it, and `noncomputable` cannot take it away. -/
def isLeansOwn (env : Environment) (types : Array Name) (f : Name) : CoreM Bool := do
  -- The compiler names what it takes out of a function after that function.
  let mut owner := f
  while !env.contains owner && !owner.isAnonymous do owner := owner.getPrefix
  if let .str (.str _ choice) "splitter" := owner then
    if choice.startsWith "match_" then return true
  if Meta.isMatcherCore env owner || env.isProjectionFn owner || isAuxRecursor env owner ||
      isNoConfusion env owner then
    return true
  if let some info := env.find? owner then
    if info.type.isConstOf ``ParserDescr || info.type.isConstOf ``Macro then return true
  let some place ← findDeclarationRanges? owner
    | return types.any fun type => [`ctorIdx, `ofNat].any fun n => (type ++ n).isPrefixOf owner
  types.anyM fun type => do
    let some whole ← findDeclarationRanges? type | return false
    return whole.range.pos.line ≤ place.range.pos.line && place.range.endPos.line ≤ whole.range.endPos.line

run_cmd do
  let env ← getEnv
  let mut misplaced : Array String := #[]
  let mut inPlace : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless name.getRoot == `LeanGz do continue
    -- Functions with a body, and those whose body is C text.
    let code := declMapExt.getModuleEntries env i
    if roleOf? name == some .impl then
      inPlace := inPlace + code.size
      continue
    let types := env.header.moduleData[i]!.constNames.filter (env.find? · matches some (.inductInfo _))
    for f in code do
      unless ← liftCoreM (isLeansOwn env types f.name) do
        misplaced := misplaced.push s!"{f.name} has code, but {name} is no `Impl` file"
  if inPlace == 0 then throwError "no code found: the audit read nothing"
  unless misplaced.isEmpty do
    throwError m!"compiled-core audit failed:\n{"\n".intercalate misplaced.toList}"
  logInfo m!"compiled-core audit: all {inPlace} functions are in `Impl` files"

end LeanGzAudit
