import CompCert.common.Globalenvs

/-! Lean-only proof support (`CompCert/lean/support/`, CONVENTIONS §1), no Rocq counterpart: equality
of symbol environments. The port's external-call specification `S` has no symbol-preservation
property (Rocq's `ec_symbols_preserved`, used through `Events.external_call_symbols_preserved`), so
the pass proofs transport external calls along the *equality* of the symbol environments of the
source and target programs (stronger than Rocq's `Senv.equiv`). These helpers were private copies
in each pass proof (CleanupLabelsproof, Allocproof, RTLgenproof, Renumberproof, Tailcallproof,
Constpropproof, CSEproof, Selectionproof, Cminorgenproof, Cshmgenproof, SimplExprproof,
SimplLocalsproof, Asmgenproof, Tunnelingproof, Linearizeproof, Debugvarproof, Deadcodeproof, ...). -/

namespace CompCert.SenvEq

open CompCert.Globalenvs

/-- `Senv.equiv` and equal `nextblock` give equal symbol environments (`invert_symbol` is
determined by `find_symbol`, by the fields of `Senv.t`). -/
theorem senv_eq_of_equiv {se1 se2 : Senv.t} (E : Senv.equiv se1 se2)
    (N : Senv.nextblock se2 = Senv.nextblock se1) : se2 = se1 := by
  obtain ⟨F, P, V⟩ := E
  have I : ∀ b, Senv.invert_symbol se2 b = Senv.invert_symbol se1 b := by
    intro b
    cases h1 : Senv.invert_symbol se1 b with
    | some id => exact se2.find_invert_symbol id b ((F id).trans (se1.invert_find_symbol id b h1))
    | none =>
      cases h2 : Senv.invert_symbol se2 b with
      | none => rfl
      | some id =>
        have h := se1.find_invert_symbol id b ((F id).symm.trans (se2.invert_find_symbol id b h2))
        rw [h1] at h; cases h
  cases se1; cases se2
  obtain rfl := funext F; obtain rfl := funext P; obtain rfl := funext I; obtain rfl := funext V
  subst N; rfl

/-- The symbol tables built by `Genv.add_globals` depend only on the identifiers defined. -/
theorem add_globals_symb {A B V W : Type}
    {R : AST.ident × AST.globdef A V → AST.ident × AST.globdef B W → Prop}
    (hR : ∀ a b, R a b → a.1 = b.1) :
    ∀ (l1 : List (AST.ident × AST.globdef A V)) (l2 : List (AST.ident × AST.globdef B W)),
    Coqlib.list_forall2 R l1 l2 →
    ∀ (g1 : Genv.t A V) (g2 : Genv.t B W),
    g1.genv_symb = g2.genv_symb → g1.genv_next = g2.genv_next →
    (Genv.add_globals g1 l1).genv_symb = (Genv.add_globals g2 l2).genv_symb ∧
    (Genv.add_globals g1 l1).genv_next = (Genv.add_globals g2 l2).genv_next := by
  intro l1 l2 h
  induction h with
  | list_forall2_nil => intro g1 g2 hs hn; exact ⟨hs, hn⟩
  | list_forall2_cons a1 al b1 bl hab _ ih =>
    intro g1 g2 hs hn
    apply ih
    · simp only [Genv.add_global, hs, hn, hR _ _ hab]
    · simp only [Genv.add_global, hn]

/-- Two symbol environments with the same operations are equal (the other fields are proofs). -/
theorem senv_ext {s1 s2 : Senv.t} (h1 : s1.find_symbol = s2.find_symbol)
    (h2 : s1.public_symbol = s2.public_symbol) (h3 : s1.invert_symbol = s2.invert_symbol)
    (h4 : s1.block_is_volatile = s2.block_is_volatile) (h5 : s1.nextblock = s2.nextblock) :
    s1 = s2 := by
  cases s1; cases s2
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

end CompCert.SenvEq
