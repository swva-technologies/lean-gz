-- SPDX-License-Identifier: MIT
module

public import Lean.Data.Options

/-!
# Options that a translation sets

A translation starts by turning off some linters of Mathlib. Lean refuses an option it does
not know, so they are declared here.
-/

public section

/-- Has no effect. -/
register_option linter.dupNamespace : Bool := { defValue := false }
/-- Has no effect. -/
register_option linter.hashCommand : Bool := { defValue := false }
/-- Has no effect. -/
register_option linter.style.whitespace : Bool := { defValue := false }
/-- Has no effect. -/
register_option linter.style.setOption : Bool := { defValue := false }
/-- Has no effect. -/
register_option linter.style.longLine : Bool := { defValue := false }
/-- Has no effect. -/
register_option linter.internalConstructors : Bool := { defValue := false }
