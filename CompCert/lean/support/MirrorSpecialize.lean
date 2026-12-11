-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Lean.Elab.Command

/-!
# `mirror_specialize`: the theorems of a functor application

Lean-only (no Rocq counterpart). Rocq's `Module Int := Make(Wordsize_32)` creates `Int.x` for
every declaration `x` of the functor `Make`. The port's `Make` is a namespace of declarations
generic over the width (`CompCert.Wrd`, with the class `Integers.WORDSIZE w`), and each functor
application is a namespace (`CompCert.Int`, ...) whose definitions are hand-written abbreviations
(`abbrev add (x y : int) : int := Wrd.add x y`). This command produces the theorems:

  `mirror_specialize CompCert.Wrd 32 CompCert.Int.int : add_commut add_assoc ...`

declares, in the current namespace `N`, for each listed name `x`, the theorem `N.x` whose
statement is `CompCert.Wrd.x`'s at width `32`, with every generic definition `@Wrd.f 32 a₁ … aₙ`
replaced by `N.f a₁ … aₙ` when `N.f` is a definition, and `Wrd.int 32` / `Wrd 32` replaced by the
given type (`N.int`; `CompCert.Ptrofs` for the `Ptrofs` module, so dot notation works). So
`Int.add_commut : ∀ x y : Int.int, Int.add x y = Int.add y x`, and `rw [Int.add_commut]` works on
terms built from the `Int` definitions. The proof is the generic theorem applied to the width and
the `WORDSIZE` instance; the kernel checks the statement (definitional unfolding of the
abbreviations).

Only the names the Rocq development uses module-qualified are specialised (CONVENTIONS §5); the
others are reached as `Wrd.x`.
-/

namespace CompCert.MirrorSpecialize

open Lean Meta Elab Command

/-- Replace `@src.f w a₁ … aₙ` by `tgt.f a₁ … aₙ` (when `tgt.f` is a definition), and
`src.int w` and `src w` (the type `Wrd w` itself) by `ty`. -/
partial def replaceGeneric (env : Environment) (src tgt : Name) (w ty : Expr) : Expr → Expr
  | e@(.app ..) =>
    let fn := e.getAppFn
    let args := e.getAppArgs.map (replaceGeneric env src tgt w ty)
    match fn with
    | .const c _ =>
      if c == src && args.size ≥ 1 && args[0]! == w then
        mkAppN ty (args.extract 1 args.size)
      else if c.getPrefix == src && args.size ≥ 1 && args[0]! == w then
        let rest := args.extract 1 args.size
        if c == src ++ `int then mkAppN ty rest
        else
          let t := c.updatePrefix tgt
          match env.find? t with
          | some (.defnInfo _) => mkAppN (.const t []) rest
          | _ => mkAppN fn args
      else mkAppN (replaceGeneric env src tgt w ty fn) args
    | _ => mkAppN (replaceGeneric env src tgt w ty fn) args
  | .lam n d b bi => .lam n (replaceGeneric env src tgt w ty d) (replaceGeneric env src tgt w ty b) bi
  | .forallE n d b bi =>
    .forallE n (replaceGeneric env src tgt w ty d) (replaceGeneric env src tgt w ty b) bi
  | .letE n t v b nd =>
    .letE n (replaceGeneric env src tgt w ty t) (replaceGeneric env src tgt w ty v)
      (replaceGeneric env src tgt w ty b) nd
  | .mdata m e => .mdata m (replaceGeneric env src tgt w ty e)
  | .proj s i e => .proj s i (replaceGeneric env src tgt w ty e)
  | e => e

/-- `mirror_specialize Src w Ty : x₁ … xₙ` (see the module documentation). -/
syntax (name := mirrorSpecialize)
  "mirror_specialize " ident ppSpace num ppSpace ident " :" (ppSpace ident)+ : command

@[command_elab mirrorSpecialize] def elabMirrorSpecialize : CommandElab := fun stx => do
  match stx with
  | `(mirror_specialize $src:ident $w:num $ty:ident : $names:ident*) =>
    let tgt ← getCurrNamespace
    liftTermElabM do
      let tyC ← realizeGlobalConstNoOverloadWithInfo ty
      let wE := mkNatLit w.getNat
      let src := src.getId
      for n in names do
        let srcC := src ++ n.getId
        let info ← getConstInfo srcC
        unless info matches .thmInfo _ do
          throwErrorAt n "mirror_specialize: {srcC} is not a theorem"
        let lvls := info.levelParams.map mkLevelParam
        let mut val := mkConst srcC lvls
        let mut typ := info.type
        match typ with
        | .forallE _ (.const ``Nat []) b _ =>
          val := mkApp val wE; typ := b.instantiate1 wE
        | _ => throwErrorAt n "mirror_specialize: {srcC} does not start with the width binder"
        repeat
          match typ with
          | .forallE _ d b .instImplicit =>
            let inst ← synthInstance d
            val := mkApp val inst; typ := b.instantiate1 inst
          | _ => break
        let typ' := replaceGeneric (← getEnv) src tgt wE (mkConst tyC) typ
        let decl := Declaration.thmDecl
          { name := tgt ++ n.getId, levelParams := info.levelParams, type := typ', value := val }
        addDecl decl
        addDeclarationRangesFromSyntax (tgt ++ n.getId) n
  | _ => throwUnsupportedSyntax

end CompCert.MirrorSpecialize
