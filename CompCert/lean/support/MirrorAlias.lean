import Lean.Elab.Command

/-!
# `mirror_alias`: name-resolution aliases for renamed declarations

Lean-only (no Rocq counterpart). `mirror_alias old => new`, written inside the namespace where
`old` would live, makes the identifier `old` resolve to the constant `new`.

Unlike a deprecated `abbrev`/`theorem` wrapper, an alias is the *same constant*, so the name works
everywhere: `simp [old]`/`unfold old` (equation lemmas), `rw [old]`, patterns (constructors), dot
notation (`x.old`), `open ... in`. It is the mechanism Lean's `export` uses, with a renaming.
Limitation: structure-instance notation `{ s with old := v }` does not see aliased field names.

The refactoring used it for old names during the renaming to Rocq's names; those aliases are gone.
The ones left (`grep -rn 'mirror_alias' CompCert`: lib/Zbits, common/Errors, common/AST,
cfrontend/Csyntax, cfrontend/Clight, backend/Locations, backend/Linear, lean/exec/CompositeEnvWf) are kept
on purpose (dot notation in a type's namespace, Rocq module aliases, `Zbits.Z.*`; ADAPTATIONS §2.5);
only these files import this module.
-/

open Lean Elab Command in
/-- `mirror_alias old => new`: make `old` (relative to the current namespace) resolve to the
constant `new` (resolved in the current scope). -/
elab "mirror_alias " old:ident " => " new:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo new
  let ns ← getCurrNamespace
  modifyEnv fun env => addAlias env (ns ++ old.getId) n
