-- SPDX-License-Identifier: MIT
import Lean
import LeanGzAudit.Roles

/-!
# Compiling a specification for the tests

A specification is `noncomputable`, so nothing can run it in place of the code that is proved. The
tests still have to run it. `compile_specifications` makes code for a definition and for all that it names, from
the equation that Lean proved of it. Code of a test that names the definition then runs that.

Only tests import this file, and no proof rests on it. That the code gives what the definition means is
Lean's compiler's to say, as it was when the definitions themselves were compiled.
-/

namespace LeanGzAudit

open Lean Meta Elab Command

/-- The name of the code for a definition. -/
def codeName (decl : Name) : Name := `LeanGzAudit.Code ++ decl ++ `run

/-- Whether something is a definition of a specification, and has no code. -/
def lacksCode (env : Environment) (decl : Name) : Bool :=
  roleOfDecl? env decl == some .spec && isNoncomputable env decl &&
    env.find? decl matches some (.defnInfo _)

/-- Makes code for a definition, and first for those that it names. -/
partial def compileCopy (decl : Name) : MetaM Unit := do
  if (← getEnv).contains (codeName decl) then return
  let some (.defnInfo d) := (← getEnv).find? decl | throwError "{decl} is no definition"
  let some equation ← getUnfoldEqnFor? decl (nonRec := true) | throwError "{decl} has no equation"
  let body ← forallTelescope (← getConstInfo equation).type fun xs type => do
    let some (_, _, right) := type.eq? | throwError "{equation} is no equation"
    mkLambdaFVars xs right
  for used in body.getUsedConstants do
    if used != decl && lacksCode (← getEnv) used then compileCopy used
  let env ← getEnv
  -- A definition that calls itself calls its code, so the code is `unsafe` and says nothing to a proof.
  let body := body.replace fun
    | .const used levels =>
      if used == decl || env.contains (codeName used) then some (.const (codeName used) levels) else none
    | _ => none
  addAndCompile <| .defnDecl
    { d with name := codeName decl, value := body, safety := .unsafe, hints := .opaque }
  -- What the compiler takes in place of the definition: the same by `rfl`, and run by the code above.
  let copy := codeName decl ++ `copy
  let meant := Lean.mkConst decl (d.levelParams.map Level.param)
  addDecl <| .defnDecl { d with name := copy, value := meant, hints := .abbrev }
  setEnv (← ofExcept (Compiler.implementedByAttr.setParam (← getEnv) copy (codeName decl)))
  compileDecls #[copy]
  let same := copy ++ `same
  addDecl <| .thmDecl
    { name := same, levelParams := d.levelParams
      type := ← mkEq meant (Lean.mkConst copy (d.levelParams.map Level.param)), value := ← mkEqRefl meant }
  Compiler.CSimp.add same .global

/-- Makes code for some definitions of the specification, and for all that they name. -/
elab "compile_specifications" names:ident+ : command => liftTermElabM do
  for name in names do compileCopy (← realizeGlobalConstNoOverload name)

end LeanGzAudit
