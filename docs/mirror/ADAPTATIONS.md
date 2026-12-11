# Mirror adaptations: systematic differences between the Lean mirror files and Rocq

Each Rocq file `CompCert-3.17/<dir>/<F>.v` has one Lean file `CompCert/<dir>/<F>.lean` with the same
comments, declarations, names, statements and order (CONVENTIONS.md; how to read a pair:
READING.md). This file lists, by kind, every *systematic* difference between the two: what Lean has
instead of Rocq's text, why, and what restores the meaning. Single declarations that are not ported,
have another name or keep another body are rows of EXCEPTIONS.md. Per-file numbers are in the
generated STATUS.md.

How the port got here (the transitional compatibility layers, the tracks, the decisions taken on the
way) is recorded in the track journals (not published), not here. Lean comments cite
entry codes of former versions of this file (`ADAPTATIONS O3`, `X9`, `BD11`, ...): the appendix maps
each code to the section that now covers it.

Contents: 1 representations · 2 names, namespaces, notations · 3 module types and functors ·
4 sections, binders, statement shapes · 5 extraction parameters · 6 external calls and the
hypotheses of `compileCorrect` · 7 executable definitions that differ · 8 Lean-only material ·
9 trusted definitions that changed (former equivalence evidence) · 10 the end-to-end theorems · 11 per-file notes on proof structure · 12 known residual differences · appendix: entry
codes.

## 1. Representation choices

The maintainer decided to keep three representations of the pre-refactor port, with Rocq's API
(names and lemmas) layered on top: machine integers as `BitVec`, `positive` as `Nat`, floats as IEEE
bit patterns. Rocq's proof fields are restored as Lean `Prop` fields.

### 1.1 Machine integers

- `lib/Integers.lean`: `abbrev Wrd w := BitVec w`; `Byte`, `I32`, `I64`, `Ptrofs` are `Wrd 8/32/64/64`.
  Rocq's record `int` is `Wrd.int w`; `mkint`, `intval` (definitions) and the theorem `intrange` play
  its constructor and fields (EXCEPTIONS `lean-name` rows). `Int.unsigned x` is in range by
  construction.
- The functor `Make (WS : WORDSIZE)` is the generic namespace `CompCert.Wrd` over the width
  (`class WORDSIZE (wordsize : Nat) : Prop`, instances at 32, 8, 64); definitions without an `int`
  argument take the width explicitly (`repr w x`, `modulus w`). `Int`, `Byte`, `Int64`, `Ptrofs` are
  namespaces of abbreviations at `CompCert.Int` ... (core-name clash rule, §2.1); `Ptrofs` keeps a few
  `@[inline] def`s (`unsigned`, `signed`, `repr`, `add`, ...). The lemmas of `Make` are specialised to
  each instance by the Lean-only command `mirror_specialize` (`lean/support/MirrorSpecialize.lean`).
- `Ptrofs` and `Int64` are definitionally equal (both `BitVec 64`): `Ptrofs.to_int64`/`of_int64` are
  identities up to `repr`, the `agree64` lemmas are immediate, and `Ptrofs.to_int_of_int`,
  `of_int64_to_int64`, `to_int64_of_int64` hold without Rocq's section hypothesis (stronger). The
  AGREE32 lemmas keep their premise `Archi.ptr64 = false` and are proved by contradiction.
- The operations keep native `BitVec` bodies; each has Rocq's body as an equation theorem
  `<name>_rocq_body` (27; EXCEPTIONS `body` rows of `lib/Integers.v`). `signed` is `BitVec.toInt`
  (`signed_rocq_body` needs `[WORDSIZE w]`, Rocq's formula differs at width 0).
- The public Lean-only `Wrd` layer of `lib/Integers.lean` (conversions such as `Wrd.lowOf`,
  `zeroExtendTo`, `signExtendTo`, the `*_def` unfolding lemmas) and `lean/support/IntegersPort.lean`
  (the port's BitVec lemma library, imported by `common/Values` and a few proof files) are kept as
  part of this representation decision.

### 1.2 `positive` is `Nat`

- `lib/Coqlib.lean`: `abbrev positive := Nat` (exported to `CompCert` with `zdiv`, `zmod`, `zquot`,
  `zrem`, `zdivides`, `align`). `Pos.succ x` is `x + 1`, `Pos.pred` is `x - 1`, `xH` is `1`, `Pos.size p`
  is `Nat.log2 p + 1`. The tactic `extlia` unfolds `positive`, `Plt`, `Ple` before `omega`.
  `positive_rec` gives key `0` the value of key `1`.
- The key `0` does not exist in Rocq. The maps ignore it (`PTree.set 0` is a no-op, `PTree.get 0 =
  none`: `CompCert.PTree.get_zero`, `lean/support/MapsPositive`); the loader rejects identifier `0` (`decPos` in `lean/exec/*Load`); a
  definition that inserts into a map silently drops key `0` (e.g. `build_composite_env`), which the
  premises below account for.
- **Positivity premises (CONVENTIONS P3).** A Rocq statement that would be false at `0` gets a
  premise `0 < x` (or a positivity field) in a negative position, never in a conclusion, so the Lean
  theorem is not weaker than Rocq's on any instance that exists in Rocq. The list, by file:

  | file | declarations with a positivity premise or field |
  |---|---|
  | lib/Coqlib | `Ppred_Plt`, `positive_Peano_ind` (also in the step premise), `positive_rec_succ` |
  | lib/Maps | Lean-only fields `elt_ok` of `TREE`/`MAP` (`0 < i` for PTree/PMap, `True` otherwise) premising `gss`/`gsspec`; field `get_ok` of `TREE`; `INDEXED_TYPE.index_pos`; `Tree_Properties.of_list_dom`, `of_list_unique`, `of_list_norepet`, `cardinal_set` (`T.elt_ok k`); `prev_append_prev`, `prev_involutive`; `xelements_keys_norepet` (`0 < mask`, `acc < mask`) |
  | lib/Lattice | `LPMap1.gsspec`, `LPMap.gsspec` (`0 < q`) |
  | common/AST | `prog_defmap_dom`, `prog_defmap_unique`, `prog_defmap_norepet` |
  | common/Globalenvs | `find_symbol_exists` |
  | common/Memory | Lean-only field `mem'.nextblock_pos : 1 ≤ nextblock` |
  | common/Unityping | `set_sound`, `set_list_sound`, `move_sound`; `solve_rec_sound`, `solve_constraints_incr`, `solve_sound` (every variable of `te_equ` positive) |
  | cfrontend/Ctypes | `build_composite_env_charact` |
  | backend/Kildall | `propagate_succ_charact`, `propagate_succ_list_charact`, `good_state.gs_stable`, Dataflow `fixpoint_solution`, `fixpoint_allnodes_solution`, `fixpoint_nodeset_solution`, `fixpoint_entry`, constructor `reachable_left`, `add_successors_correct`, `make_predecessors_correct_1/2`, `predecessors_correct`, `multiple_predecessors`, Backward `fixpoint_allnodes_solution`, BBlock `propagate_successors_charact2`, `state_invariant` (the module-type fields carry the same premises) |
  | backend/Tailcallproof | constructors `is_return_move` (`0 < r'`), `transf_instr_tailcall` (`0 < res`), `match_stackframes_tail` (`0 < res`) |
  | backend/Renumberproof | `renum_cfg_nodes` (`0 < y`) |
  | backend/Linearizeproof | `reachable_entrypoint`, `reachable_successors`; `match_stackframes`/`match_states` take `(reachable f) !! pc = true ∨ pc = 0` for Rocq's `REACH` |
  | backend/NeedDomain | `eagree_update_1`, `eagree_update` |
  | backend/ValueAnalysis | `analyze_entrypoint`, `analyze_successor`, `analyze_succ`, `sound_succ_state`; `sound_step_base_gen`, `sound_step_base`, `sound_step` take `state_nodes_positive st` (Lean-only `function_nodes_positive`, `state_nodes_positive`, `nodes_positive_inv`, `genv_nodes_positive`) |
  | backend/Constpropproof, CSEproof, Deadcodeproof | section variable `POS : ValueAnalysis.genv_nodes_positive (Genv.globalenv prog)` |
  | backend/CSEdomain | Lean-only fields `nextPositive`, `equationsPositive`, `regsPositive` of `wf_numbering` |
  | backend/CSEproof | `valnum_reg_holds`, `valnum_regs_holds`, `valnum_builtin_arg(s)_holds`, `update_reg_charact`, `add_rhs_holds`, `add_op_holds`, `add_load_holds`, `add_builtin_holds`, `add_store_result_hold`, `transfer_builtin_holds`; constructors `match_stackframes_cons`, `match_states_intro` (`FunctionPositive f`, `StackPtrPositive sp`), `match_states_call` (`FundefPositive f`); section variable `hpositive : ProgramPositive prog` |
  | backend/Deadcodeproof | `eagree_set_res`, `transf_external_call` (`∀ r, res = .BR r → 0 < r`); `step_simulation` (`StatePositive S1`) |
  | backend/Inlining | `shiftpos 0 _ = 0` (executable guard, EXCEPTIONS) |
  | backend/Inliningspec | `shiftpos_eq`, `shiftpos_inj`, `shiftpos_diff`, `shiftpos_below`, `shiftpos_above`, `shiftpos_not_below`; `add_moves_spec`, `set_instr_same`, `expand_instr_spec`, `iter_expand_instr_spec`, `expand_cfg_rec_spec`, `expand_cfg_spec`, section hypothesis `rec_spec`; constructor `tr_function_intro` (`0 < ctx.dreg`) |
  | backend/Inliningproof | `sreg_below_diff`, `context_below_lt`, `context_below_diff`, `agree_set_reg`, `agree_regs_init_regs`, `tr_moves_init_regs`; field `DREG : 0 < ctx.dreg` of `match_stacks_cons`, `match_stacks_inside_inlined`, `match_regular_states`, `match_call_regular_states` |
  | backend/Unusedglobproof | field `match_prog_1.match_prog_positive`; `SPPOS`/`TSPPOS` in `match_stacks_cons`, `match_states_regular`; `used_not_defined_2`; the set membership `IS.In x s := x = 0 ∨ s ! x = some ()` (`0` belongs to every set, so that `transf_program_match` holds for `Oaddrsymbol 0`), hence the disjunct `id = 0 ∨` of the field `valid_used_set.used_defined` |
  | backend/Allocproof | `subst_reg_satisf`, `subst_reg_kind_satisf_makelong/lowlong/highlong`, `parallel_assignment_satisf(_2)`, `transfer_use_def_satisf`, `function_return_satisf`, `compat_entry_satisf`, `parallel_set_builtin_res_satisf`, `analyze_successors`, `satisf_successors` (discharged from the type checker's rejection of register `0`, `lean/support/RTLtypingPositiveProof`) |
  | backend/Cminortyping | `def_env` (executable guard, EXCEPTIONS), `def_set_params`, `def_set_locals` |
  | backend/RTLtyping | the completeness lemmas, on the registers given to `S.set`/`S.move` |
  | backend/RTLgenspec | `add_instr_at`, `update_instr_at`, `add_var_find`, `new_reg_target_ok`, `alloc_reg_target_ok`, `alloc_regs_target_ok`, `new_reg_return_ok`, `alloc_optreg_map_ok`, `add_move_charact`; the `*_charact` lemmas (`POS : 0 < s.st_nextreg`, `POSN : 0 < s.st_nextnode`; `transl_stmt_charact` also `GOTO`); constructors `target_reg_other`, `return_reg_ok_some`, `reg_map_ok_novar`, `tr_Elet`, `tr_CElet`, `tr_XElet`, `tr_builtin_res_fresh`, `tr_function_intro` |
  | backend/RTLgenproof | Lean-only fields `map_wf_vars_pos`, `map_wf_letvars_pos` of `map_wf`; `add_vars_wf`, `match_set_params_init_regs`, `add_letvar_wf`, `tr_move_correct`, `match_init_env_init_reg` |
  | cfrontend/Cshmgenproof | constructor `match_Kcall_normalize` (`1 ≤ id`) |
  | cfrontend/Cminorgenproof | `assign_variable_sound`, `set_locals_inside`, `assign_variables_sound`, `build_compilenv_sound` |
  | cfrontend/SimplExprspec | `tr_expression_intro`, `tr_expr_stmt_intro`, `tr_if_intro` (temporaries positive); `transl_*_meets_spec` (`0 < gen_next g`); `transl_function_spec`, `transl_fundef_spec` (`0 < first_unused_ident ()`) |
  | cfrontend/SimplExprproof | `transf_program_match` (`0 < first_unused_ident ()`), `step_tr_rvalof`; structure `TrTopPos` carried by `match_Kcall`, `match_exprstates` |
  | cfrontend/SimplLocalsproof | `add_local_variable_charact`, `create_undef_temps_charact`, `match_alloc_variables`, `match_envs_alloc_variables` (both: the hypothesis `∀ id ∈ var_names vars, 0 < id`; the entry simulation uses the private hypothesis-free form `match_envs_alloc_variables_np`, whose last conjunct carries `0 < id` and is unused) |
  | driver/Compiler, Complements | `transf_c_program_match`, `transf_c_program_correct`, `separate_transf_c_program_correct`, their `*P` versions and the Complements theorems: `hfirst : 0 < O.first_unused_ident ()` |

- **Key shifts.** Where a Rocq structure ignores key `0` but the port's register or node `0` must be
  stored, the Lean code stores `x` at key `x + 1`: NeedDomain `NE.get`/`NE.set` (`NE.gsspec` without
  premise), Tunneling `U.PTreeMAP` (a `PTree` as `UnionFind.MAP`), Linearize `Nodeset.mem`/`add`
  (without the shift, `nodeset_of_list [0, 0]` would succeed and `enumerate_norepet` would be false).
- **Executable tests of `0`** (EXCEPTIONS `BODY:` rows): Tailcall `is_return`/`transf_instr`, Cshmgen
  `make_funcall`, Inlining `shiftpos`, Cminortyping `def_env`, the solver of Cminortyping/RTLtyping.
- **Positivity proofs.** The facts that Rocq gets from the type are proved by Lean-only lemmas: private
  ones next to their use (`postorder_positive` in Renumberproof, `ptree_get_pos` copies in Inliningspec,
  Unusedglobproof, NeedDomain, ...) and the modules of `lean/support/` listed in §8.2 (node and register
  positivity of every RTL pass output, discharged in `driver/Compiler.lean`).

### 1.3 Floats

- `lib/Floats.lean`: `abbrev float := CFloat`, `float32 := CFloat32`, structures holding the IEEE bit
  pattern; native `Float`/`Float32` (Lean's IEEE model) are used only to compute. NaN signs and
  payloads are preserved. There is no Flocq: `Floats.nan_pl prec pl := 0 < pl && pl < 2^(prec-1)`,
  `Float.nanParts` and private `B754_nan` stand in for Flocq's constructors; `ZofB` is
  `truncToInt`/`truncToIntRange`, `BofZ` is `ofNative (Float.ofInt _)`, `Bexact_inverse` is
  `exactInverseBits`, `Bcompare` is `Float.compare : Option Ordering` (Rocq's `Datatypes.comparison` is
  `Ordering`).
- The operations keep bit-level or native bodies (EXCEPTIONS `BODY:` rows of `lib/Floats.v`); `mul` by
  exactly 2.0 is `add x x` and `div` by an exact power of two multiplies by the inverse, so that Rocq's
  `mul2_add` and `div_mul_inverse` hold. The theorems that need Flocq's real-number semantics are
  `omitted` rows; `lib/IEEE754_extra.lean` is a stub except `int_round_odd`.

### 1.4 Maps

- `lib/Maps.lean`: the three-constructor radix tree `inductive CompCert.Maps.PTree (Leaf | Node l o r)`
  with `abbrev tree`/`t`, instead of Rocq 3.17's canonical trees (`tree'`, `Nodes`: `omitted` rows).
  `extensionality` is false for it; its Rocq consequences (`gsident`, `set2`, `elements_extensional`,
  ...) are proved directly, and `tree_ind`'s node case has no `not_trivially_empty` premise. The
  reversed-path helpers (`map'`, `xelements'`, `xkeys`, `prev_append`, `prev`) take a pair
  `(mask, acc)`. `PMap.t` is a structure with fields `default` and `tree` (Rocq's `fst`/`snd`).
  `fold`/`fold1` go through `elements` (`BODY:` rows).

### 1.5 Sets and other data structures

| Rocq | Lean | where |
|---|---|---|
| `Regset := FSetAVL.Make(OrderedPositive)` | `PTree Unit` with Lean-only `empty`, `mem`, `add`, `remove`, `elements`, `union`, `Subset` | backend/Registers |
| `IS` (FSetAVL) | `IS.t := PTree Unit`, Lean-only `IS.In` (see §1.2), `IS.Subset`, `IS.union` | backend/Unusedglob(proof) |
| `VSet` (FSetAVL) | `PTree Unit` with `VSet.{t,empty,mem,add,singleton,union,In}` | cfrontend/SimplLocals |
| `Nodeset` (FSetAVL) | `PTree Unit` with the key shift of §1.2 | backend/Linearize |
| `RegSet` (FSetAVL of mreg) | `List mreg` | backend/Bounds |
| `Labelset` (FSetAVL) | `List label` (`add` conses, `mem` decides `∈`) | backend/CleanupLabels |
| `Mergesort.Sort` | insertion sort `Sort_.sort` | lib/Postorder |
| Rocq stdlib FSetAVL/MSetAVL (for FSetAVLplus) | `lean/support/FSetAVL.lean` (Rocq names, `Nat` heights, proofs through `toList`) | lib/FSetAVLplus |
| `FSetInterface.WS` (for `LFSet`) | Lean-only `structure FSetInterface_WS` (the part `LFSet` uses); Liveness instantiates it as `RegsetWS` | lib/Lattice, backend/Liveness |

Other choices: `regset := preg → val` and `addrmode` as a structure (x86/Asm); `block_of_binding`
returns a right-nested triple (Csem); `String` for Rocq's `string`; Rocq's `res` monad with Lean
do-notation (`instance Monad res`, bind `Errors.bind`).

### 1.6 Restored proof fields and `Prop` predicates

- Rocq's proof fields are Lean `Prop` fields with Rocq's names, erased at run time:
  `Mem.mem'.access_max`, `nextblock_noaccess`, `contents_default` (common/Memory); `composite.co_sizeof_pos`,
  `co_alignof_two_p`, `co_sizeof_alignof` and `program.prog_comp_env_eq` (cfrontend/Ctypes); the six
  proof fields of `Senv.t` and `genv_symb_range`, `genv_defs_range`, `genv_vars_inj` of `Genv.t`
  (common/Globalenvs); the fields of `Bounds.bounds`; `RTLgen.state.st_wf` with `state_incr` and the
  dependent `res A s`; Inlining's `res` with `R x s' (I : sincr s s')`; SimplExpr's `result A g` with its
  `Ple` component (constructor `Res`, not exported). Each memory operation builds its proofs as Rocq's
  does (`drop_perm` with a dependent `if h : rangePerm ...`).
- Lean-only predicates kept beside them: `Senv.Wf` (true of every environment, `Senv.wf`; premise of
  the pinned hypotheses, §6) and `Mem.Wf` (true of every memory, `Mem.wf_of_fields`, in
  `lean/support/ExtSpecHypotheses`). The proofs read the restored fields of `Genv.t` directly
  (`genv_symb_range`, `genv_defs_range`, `genv_vars_inj`).
- Permissions are `Prop`s (`perm`, `range_perm`, `valid_access`, `valid_block`, `perm_order'`,
  `perm_order''`) with `Decidable` instances (`perm_dec`, `range_perm_dec`, `valid_access_dec`, ...)
  computed by Lean-only Booleans (`permb`, `rangePerm`, `validAccess`, `validBlock`, with `permb_iff`,
  `rangePerm_iff`, `validAccess_iff`). The memory operations test the Booleans (EXCEPTIONS `BODY:` rows
  of `common/Memory.v`).

### 1.7 Coinduction

Lean has no coinductive types. Rocq's `CoInductive` predicates are greatest fixed points
(`lean/support/Coinduction.lean`: `GreatestFixedPoint`, `fold`, `unfold`, `coinduct`) with one
constructor-like theorem per Rocq constructor, named after it (EXCEPTIONS `lean-name` rows), plus
`*_coind` principles: Smallstep `forever`, `forever_N`, `forever_plus`, `forever_silent`,
`forever_silent_N`, `forever_reactive`; Determinism `possible_traceinf`, `possible_traceinf'`; Cminor
`evalinf_funcall`/`execinf_stmt` (one fixed point over a private index); ClightBigstep
`execinf_stmt`/`evalinf_funcall` (the same pattern); Cstrategy `evalinf_*`.
`Events.traceinf := Nat → event` (bisimilarity `traceinf_sim` is pointwise equality),
`traceinf' := Nat → {t // t ≠ E0}`. `Determinism.world` is a strictly positive `inductive` with an
`Inhabited` instance (needed by `partial def`s); infinite worlds are built by `partial def mkWorld` in
`lean/exec/Interp.lean`. `Behaviors.reacts'` is noncomputable.

### 1.8 Decisions, division, recursion

- `{P}+{~P}` is `Decidable P` (CONVENTIONS P2); the Rocq deciders are abbreviations of the instances
  (`peq := Nat.decEq`, `zeq`, `zlt`, `zle`, `plt`, `Loc.eq`, `slot_eq`, `ireg_eq`, `eq_debuginfo`, ...;
  derived `DecidableEq` for AST, Op, Values, Allocation, CSEdomain types). `if peq x y` is written
  `if x = y`; when the decider is a variable, `@ite _ (x = y) (dec_eq x y) a b`.
- `Z.div`/`Z.modulo` are the floor operations `zdiv`/`zmod`, `Z.quot`/`Z.rem` are `zquot`/`zrem`; `/` and
  `%` on `Int` never stand for a Rocq division. Rocq's `Z` is written `Int` (CONVENTIONS P5, C6).
- `Function`/`Program Fixpoint` with `{measure}`/`{wf}` are `termination_by` definitions (Tunneling
  `record_conds`, CminorSel `bind_exprs_rec`, ValueDomain `inval_after`/`inval_before`, Unityping
  `solve_constraints`, Globalenvs `store_zeros`, Intv `elements_rec`/`forall_rec`/`fold_rec` (measure
  `(hi - lo).toNat` for Rocq's `Zwf lo`), Parmov `parmove_aux` (`decreasing_by` Rocq's obligation
  `measure_decreasing_2`)); Initializers' `transl_init_rec`/`transl_init_array`/`transl_init_struct`
  with the local `init` are one `mutual` block of `termination_by` definitions (Rocq's nested `fix init`
  on the members, which Lean's structural recursion does not accept). These compile to their
  recursive code, no `@[csimp]` needed. Rocq's `Fix`/`Fixm` of lib/Wfsimpl are definitions over
  `WellFounded.fix` (`unroll_Fix`/`unroll_Fixm` from `WellFounded.fix_eq`), used with Rocq's text:
  `WfIter.iterate` (`Fix ord_wf ...`), `PrimIter.iter` (`Fix Plt_wf (iter_step step)`, Rocq's fuel
  `10^12` kept), Inlining `expand_cfg` (`Fixm size_fenv expand_cfg_rec`). UnionFind's `repr` is
  `WellFounded.fix` (Rocq's `Wf.Fix`). `Iteration.iter`, `Inlining.expand_cfg` and
  `Postorder.postorder` run as loops through private `@[csimp]` equations (`iter_eq_iter_loop`,
  `expand_cfg_eq_expand_cfg_loop`, `postorder_eq_postorder_loop`); `WfIter.iterate` compiles through
  Lean core's `WellFounded.fix_eq_fixC`.
- Rocq standard-library names: `List.combine` is `List.zip` (same truncation; lib/Parmov);
  `clos_refl_trans` of `Relations` is a private inductive of lib/Parmov with Rocq's constructors
  `rt_step`, `rt_refl`, `rt_trans` (no other file uses it; it would move to Coqlib's prelude block if
  one did).

## 2. Names, namespaces, notations

### 2.1 Namespaces and the core-name clash rule

Each file's declarations are in `namespace CompCert.<F>`. The modules whose names clash with Lean core
(`Int`, `Int64`, `Byte`, `Ptrofs`, `Float`, `Float32`) are at `CompCert.Int` ..., not under their file's
namespace; inside the port `Int.add` is the 32-bit machine addition, and Lean core's integers are
`Int`/`_root_.Int` (seven `Int.*` lemma names shadow core lemmas, whose uses are written
`_root_.Int.…`). `Module Mem <: MEM` is `CompCert.Mem`. There is no `ℤ` notation. The Rocq `Z` bit
operations used by Zbits live in `CompCert.Coqlib.Z` (`testbit`, `land`, `shiftl`, ...).

### 2.2 Keyword clashes

| Rocq name | Lean name | file |
|---|---|---|
| `from` (parameter of `Zextract_u`/`Zextract_s`) | `from_` | lib/Zbits |
| `from` (parameter of `add_successors`) | `from_` | backend/Kildall |
| `from` (parameter of `make_cast`) | `from_` | cfrontend/Cshmgen |
| `Sort` (module `Sort := Mergesort.Sort(PositiveOrd)`) | `Sort_` | lib/Postorder |
| `extends` (section hypothesis of `STABILITY`) | `extends_` | cfrontend/Ctypes |
| `class` (section variable of `REGISTER_CLASSES`) | `class_` | lib/Parmov |
| `public` (parameter of `make_program`) | `public_` | cfrontend/Ctypes |
| `extends` (definition and `MEM` field) | `«extends»` (same name, quoted) | common/Memtype, common/Memory |

Inside a section where `ge` is a `local notation`, an identifier named `ge` is written `«ge»`.

### 2.3 Constructors

After each inductive, `export T (C1 ...)` makes the constructors Rocq uses unqualified available
(`Values.val`, `memval (Undef Fragment)`, `Comparison`, `ireg`/`freg`/`crbit`/`preg`, `slot`,
`platform_builtin`, RTL/LTL `function`, RTLgenspec relations, the `Mem` records, `Linker` fields,
`semantics (Step Nostep)`, ...). Not exported because they would clash: `memval.Byte` (type `Byte`),
`CSEdomain.equation.Eq` (Lean's `Eq`), SimplExpr's `result.Res`, `Memtype`'s permission constructors
outside `CompCert.Memtype`; RTL/LTL `state`/`stackframe` constructors are written `.State`,
`.Stackframe`. Constructor binders are implicit where Rocq's proofs build them with `econstructor`
(P8), except the step relations and a few relations whose proofs pass them positionally (RTL/LTL/
Linear/Mach/Cminor/CminorSel/Csem/Cstrategy/Clight `step`, Stackingproof `match_stacks`/`match_states`,
Cop `load_bitfield`/`store_bitfield`).

### 2.4 Names that still differ from Rocq

- EXCEPTIONS `lean-name`/`namespace` rows (Integers' `Wrd`, the coinductive constructors, Floats'
  bodies, `Mem.«extends»`, Asmgen's `extcond` constructors `base`/`or`/`and`).
- `CompCert.Comparison` (with `abbrev comparison`), `CFloat`/`CFloat32` as type names,
  `Mem.mem := mem'`.
- Lean-only camelCase declarations used outside their file, each documented at its declaration
  (§8.3).

### 2.5 Kept name aliases

The transitional aliases are gone. Kept, as conveniences that dot notation or Lean's name resolution
needs (`grep -rn mirror_alias CompCert`): `AST.typ.Tptr`, `AST.xtype.Xsize_t`, `AST.memory_chunk.Mptr`,
`Errors.res.bind`, `Locations.loc.type`, `Clight.expr.typeof`, `Csyntax.expr.{Eindex, Epreincr,
Eselection, typeof}`, `Linear.reglist`, `composite_env.Wf` (lean/exec/CompositeEnvWf), and the 39
`CompCert.Zbits.Z.*` names of Rocq's standard library (`Zbits.lean`, end of file). Also kept:
`export Coqlib (positive zdiv zmod zquot zrem zdivides align)` into `CompCert`, and the abbreviation
`CompCert.ZMap A := Maps.ZMap.t A` (lib/Maps), with which the trusted Memory writes Rocq's
`ZMap.t memval` (`mem_contents`, `getN`, `setN`; `-- Lean:` line at `structure mem'`).

### 2.6 Notations and opens

Rocq notations used in statements are scoped Lean notations: Maps `!`, `!!` (parenthesised before
`=`: `(m ! x) = ...`), Registers/Mach `#`, `##`, `# <-`, CminorSel/Linking `:::`, Compiler `@@@`/`@@`
(level 60, left associative, so that Rocq's parse of `x @@ print f = x` is kept). Rocq's `++` is right-associative and Lean's left-associative: statements carry the
parentheses. Namespaces whose names clash are not opened; the uses are qualified (CminorSel does not
open Cminor, Linear/Lineartyping/Linearize do not open LTL, Selection and SelectDiv open SplitLong
`hiding` its shadowed names). The `open` lists follow Rocq's `Require Import` lists, in Rocq's order:
in full in 79 files, partially in 44 (a namespace is left out where opening it makes a name ambiguous
in Lean, e.g. AST's `transf_fundef`/`Internal` against the pass's or Ctypes', LTL's `code` against
Linear's, Errors' `bind` against Lean's); the trusted files Memdata, Memory, Memtype, Values, Coqlib,
Floats, Maps and Archi open selected names only; Rocq modules with no Lean namespace (`Memory`, the
stubs, Coq library modules) cannot be opened. The per-file list is in CONVENTIONS §12.

## 3. Module types and functors

- `Module Type S` is a `structure S` (or a `class`) whose fields are the `Parameter`s and `Axiom`s,
  with Rocq's names: Maps `TREE`, `MAP`, `INDEXED_TYPE`, `EQUALITY_TYPE`; Lattice `SEMILATTICE`,
  `SEMILATTICE_WITH_TOP`; Ordered `OrderedType`; UnionFind `MAP`, `UNIONFIND`; Kildall
  `DATAFLOW_SOLVER`, `NODE_SET`, `BACKWARD_DATAFLOW_SOLVER`, `ORDERED_TYPE_WITH_TOP`, `BBLOCK_SOLVER`;
  Memtype `MEM : Type 1`; Unityping `TYPE_ALGEBRA`; Linking `Linker` (class), `TransfLink` (Prop
  class), `Language`; Integers `WORDSIZE` (class). Lean-only fields: Maps `elt_ok`, `get_ok`,
  `index_pos`; UnionFind `sameclass_def`; Memtype pins of definitions (`loadv_def`, `valid_block_def`,
  ...).
- `Module M <: S` is `namespace M` closed by an instance `M.instS` (`Mem.instMEM`,
  `PTree.instTREE`, `RTLtypes.instTYPE_ALGEBRA`, `UF.instUNIONFIND`, ...).
- A functor is a section over its argument (`Make` over the width; Kildall's solvers over `L` and
  `NS`; `UF` over `M`; FSetAVLplus `Make` over `{X : OrderedType}`; Heaps `SplayHeapSet` over
  `E : OrderedType`, explicit in the types `R.heap E`, `t E`, implicit elsewhere).
- A functor application `Module N := F(A)` is a namespace of abbreviations, or of specialised bodies
  when the proofs unfold them (P13): Maps `ZMap` (specialised), `NMap`, `ZTree`, `IMap`, `EMap`,
  `ITree`, `PTree_Properties`; Registers `Regmap`; Mach `Regmap`; Machregs `IndexedMreg`; Tunneling
  `U`; Linearize, Liveness, Deadcode, ValueAnalysis, Allocation `DS`; Liveness `RegsetLat`; CSE
  `Numbering` (with Lean-only `Numbering.LAT`); NeedDomain `NE`, `NVal`, `NA`; ValueDomain `AVal`,
  `AE`, `VA`; Cminorgen `VarOrder`, `VarSort`; Allocation `IndexedEqKind`, `OrderedEqKind`,
  `OrderedEquation(')`, `EqSet`, `EqSet2`, `LEq`; CleanupLabels `Labelset`; Unusedglob `IS`; Heaps
  `PHeap` (`SplayHeapSet` at `OrderedPositive.instOrderedType`, the operations typed over `positive`;
  Kildall's `NodeSetForward`/`NodeSetBackward` use it as in Rocq).
- Cminortyping's `Module S := UniSolver(RTLtypes)` is the port's own solver in the namespace `S` (with
  UniSolver's names), re-exported by RTLtyping: `UniSolver` over `Unityping` ignores key `0`
  (EXCEPTIONS `BODY:` rows).
- Rocq `Context` instances of linkers that a section never uses are not declared (Linking
  `MATCH_PROGRAM_GENERIC`, Globalenvs `MATCH_PROGRAMS`).

## 4. Sections, binders, statement shapes

- **Sections** (CONVENTIONS P8, P9). `Variable`s determined by a following `Hypothesis` are implicit
  (`variable {prog tprog}` + `(TRANSL : match_prog prog tprog)`); hypotheses are `variable (H : P)`
  with `include H in` before each declaration whose proof uses them. Inside a section a definition's
  section variables are explicit arguments at its uses (`renum_pc pnum s`).
- **`Let`** is a `local notation` when Rocq's statements use it (`ge`, `tge` in the proof files;
  Linking `dm1`, `dm2`; ValueAnalysis `rm`), otherwise a private definition. SimplExprproof writes `ge`,
  `tge`, `ce` out (a notation would capture the binder names of generic helpers: EXCEPTIONS
  `omitted` row); ValueAnalysis section INIT writes `Genv.globalenv prog` in `GMATCH`. `let ge := ...`
  inside constructors and `initial_state` is unfolded.
- **Type parameters** are implicit (`{A : Type}`, P4); `Prop`-valued Rocq motives over `Type` are
  `Sort u` (P15). Exception: a type former with no other argument takes the section's type variables
  explicitly, since they cannot be inferred (lib/Parmov `moves reg`, `env reg val`, `state reg`).
- **Binders that differ.** Lemma binders follow Rocq's `∀ …, P → Q` form with Rocq's order and
  explicitness, except: the section variables of Asmgenproof1 (`ge fn`, explicit leading arguments)
  and Cexec (the execution context `E : ExecCtx` for `ge`, §6); the CONSTRUCTORS section of
  Cshmgenproof, whose section variables `e le m` are implicit and whose lemmas (`make_*_correct`,
  `transl_unop_correct`, `transl_binop_correct`, `make_load_correct`, `make_store*_correct`,
  `make_memcpy_correct`, `make_normalization_correct`, ...) keep implicit binders before the colon (a
  P8 exception documented at the section head; §12). Constructor binders keep previous-port names in
  the trusted `x86/Asm` `step` (`block instr values trace value` for Rocq's `b i vargs t vres`; a
  definition text, not changed); Selection's `sel_stmt` names its pattern variables `address value`
  for Rocq's `addr rhs` and places `relocatable` and `known` before Rocq's `ki` (§12);
  x86_64/Archi writes Rocq's `bool * positive` as `Bool × Nat` (§1.2).
- **The external-call specification.** Every semantics takes `S : ExtSpec` (§6): first argument in the
  backend (`RTL.step S ge`, `Mach.step S rao ge`, `RTL.semantics S p`), after `ge` in the front end
  (`Csem.step ge S`, Clight `semantics1/2 S p`). The proof files declare it after Rocq's section
  variables, with `hS : S.Properties` where Rocq uses the axioms of `external_functions_sem`
  (Stackingproof names them `ES`/`hES`: `S` is a location constructor there). Rocq's section
  hypotheses `external_functions_properties`/`inline_assembly_properties` are kept as such in
  Events and ValueAnalysis.
- **Explicit program or environment parameters.** Relations defined inside a Rocq section take the
  section's program as an explicit first argument when they are used outside it: Selectionproof
  `match_cont`/`match_call_cont`/`match_states` (`prog` first), Deadcodeproof `match_states prog`,
  Constpropproof, CSEproof, Inliningproof, Unusedglobproof (`p tp used`), SimplLocalsproof,
  Cshmgenproof (`prog tprog`), Cminorgenproof, Asmgenproof `match_states prog`; Stackingproof
  `match_stacks targetGe`, `match_states sourceGe targetGe`; Allocproof (`S`, target genv,
  `regalloc`); SimplExprproof `match_states prog (Clight.globalenv tprog)`; `eventually prog S`.
- **Statements stronger than Rocq's** (P16 or generalisation): the `senv_preserved_eq` lemmas of every
  pass (equality of symbol environments, stronger than `Senv.equiv`, through `lean/support/SenvEq`);
  Stackingproof's environment lemmas for any `match_prog p tp`; SimplExprproof `tr_find_label`,
  `tr_top_leftcontext` for every `tge`; CSEproof section REDUCE over any `valu`; Cshmgenproof
  `make_store_bitfield_correct` for any `ce`, `binary_constructor_correct`/`shift_constructor_correct`
  (definitions) generalised over `ge`; Values `cmpu_bool_inject` without the four pointer
  hypotheses; SelectLongproof `eval_cmplu`/`eval_cmpl` with the exact value; Asmgenproof0
  `exec_straight_steps_2'`; NeedOp's SOUNDNESS over any `Genv.t F V`.
- **Other statement shapes.** `Smallstep.eventually_later` splits Rocq's conjunction premise
  (`eventually_later'` has Rocq's form); the Kildall `Scheme`s are theorems; Tunnelingproof's
  `record_*_correct` are `noncomputable def`s over subtypes; statements with the refutable premise
  `Archi.ptr64 = false` (32-bit only) are kept and proved by contradiction (Memdata
  `decode_val_int64`, Memory `load_int64_split`, SplitLongproof `eval_addl`, ..., Allocproof
  `val_longofwords_eq_1/2`, ...).
- **Linking instances.** Rocq infers `TransfLink match_prog` from `TransfTotalLink`/
  `TransfPartialLink` by unfolding; Lean's instance resolution does not unfold, so each pass proof
  declares it (private `Transf<Pass>Link`; public where Rocq names one: `TransfSelectionLink` (also
  Rocq's name in Unusedglobproof), `TransfSimplExprLink`, `TransfSimplLocalsLink`,
  `TransfCshmgenLink`). Compiler declares Rocq's `TransfIfLink` (a `Global Instance` in Rocq too)
  and the Lean-only `TransfCSEPositiveLink` (§5).
- **Statements over Rocq's `Prop` records.** Every pass proves Rocq's `forward_simulation`
  (`transf_program_correct`), Compiler composes them and concludes Rocq's `backward_simulation`.

## 5. Extraction parameters

Rocq's extraction `Parameter`s (OCaml code) are explicit arguments or structure fields with Rocq's
names (CONVENTIONS §4), so the theorems hold for every value of them, as in Rocq. The exception is
the `Compopts` flags read inside the passes (`optim_for_size`, `propagate_float_constants`,
`generate_float_constants`, `va_strict`, `thumb`, and `debug` as SimplLocals reads it): they are
constants with CompCert's `-O` values (EXCEPTIONS `BODY:` rows of `driver/Compopts.v`), and the
theorems hold at those values only (SimplLocalsproof, SelectDivproof and Constpropproof unfold them).

| Rocq parameter | file | Lean | value used by `x86c` |
|---|---|---|---|
| `external_functions_sem`, `inline_assembly_sem` | common/Events | fields of `structure CompCert.ExtSpec`; every semantics takes `S : ExtSpec` | any `S` satisfying the hypotheses (§6) |
| `Compopts.optim_tailcalls`, `optim_constprop`, `optim_CSE`, `optim_redundancy`, `debug` (pass selection) | driver/Compopts | fields of `Compiler.Oracles` (`Unit → Bool`), read by the pipeline; Compopts keeps definitions with the `-O` values | Compopts' `-O` values |
| `Compopts.optim_for_size`, `propagate_float_constants`, `generate_float_constants`, `va_strict`, `thumb`; `debug` as read by SimplLocals | driver/Compopts | `Unit → Bool` constants read inside passes (SelectDiv, ValueAnalysis, ValueDomain, Constprop, SimplLocals); the theorems hold at these values only | the constants (`-O`) |
| `first_unused_ident` | cfrontend/SimplExpr | file variable of SimplExpr; field of `Oracles` | the Csyntax header's value |
| `more_likely` | backend/RTLgen | section variable of RTLgen; field of `Oracles` | `RTLgen.more_likely` (port of `RTLgenaux.ml`) |
| `inlining_info`, `inlining_analysis`, `should_inline` | backend/Inlining | `inlining_info := PTree.t Unit` (a candidate set), `should_inline` = membership, `inlining_analysis` an argument of `funenv_program`/`transf_program` and a field of `Oracles` | CompCert's candidates (certificate) |
| `regalloc` | backend/Allocation | section variable; field `regalloc : RTL.function → res LTL.function` of `Oracles` | `allocationOracle` (CompCert's allocation, validated) |
| `enumerate_aux` | backend/Linearize | section variable of `enumerate` ... `transf_program`; field `enumerate_aux : LTL.function → PMap.t Bool → List LTL.node` of `Oracles` | `Linearize.enumerateHeuristic` (Lean-only port of `Linearizeaux.enumerate_aux`) |
| `symbol_is_relocatable` | x86/SelectOp | explicit argument of `addrsymbol`, the Selection functions and `ConstpropOp.const_for_result` | Selection: `programSymbolIsRelocatable p` (Linux PIE policy); Constprop: the constant `SelectOp.symbol_is_relocatable = false` |
| `win64` | x86_64/Archi | `def win64 := false` | System V |
| `compile_switch` | backend/Selection | explicit argument of `sel_stmt`, `sel_function`, `sel_fundef`, `sel_program`; field of `Oracles` | `Selection.compile_switch` (= `Switch.compileSwitch`, `lean/exec/SwitchCompile.lean`, port of `Switchaux.ml`) |
| `if_conversion_heuristic` | backend/Selection | explicit argument of `if_conversion_base`, `if_conversion`, `sel_stmt` ... `sel_program`; field of `Oracles` | `Selection.if_conversion_heuristic` (port of `Selectionaux.ml`, x86 default policy; reads the Lean-only flags `Compopts.optimIfConversion`, `optimBranchless`, on which no theorem depends) |
| `print_Clight`, `print_RTL`, ... | driver/Compiler | no-op definitions (a function into `Unit` is unique) | |

- **Inlining candidates lose no generality.** Rocq's `should_inline io id f` is read only by
  `add_globdef`, folded over `prog_defs` by `funenv_program`; each step sets or removes the entry of
  `id`, so the final `funenv` depends only on the last definition of each `id` in the program. For any
  Rocq choice of `inlining_info`, `inlining_analysis` and `should_inline`, the Lean analysis that maps
  `p` to the set of identifiers whose last definition in `p` is `Gfun (Internal f)` with
  `should_inline (inlining_analysis p) id f = true` yields the same `funenv`, hence the same
  `transf_program p`. The Lean theorems, which hold for every `inlining_analysis : program →
  PTree.t Unit`, therefore cover every Rocq instance.
- `Compiler.OraclesP` is `Oracles` with a register allocator that also receives the RTL program it
  allocates (the certificate consumer locates each function in it); `transf_c_programP`,
  `transf_c_program_matchP`, `transf_c_program_correctP` are its Lean-only corollaries of Rocq's
  theorems (`OraclesP.toOracles q` fixes the program). `X86Certificate.oracles` is an `OraclesP`.
- `Compiler.match_prog_CSE p tp := CSEproof.match_prog p tp ∧ CSE.ProgramPositive p` is the CSE entry
  of `CompCert's_passes` (the positivity of CSE's input is a P3 premise of
  `CSEproof.transf_program_correct`); `TransfCSEPositiveLink` proves that linking preserves it.

## 6. External calls and the hypotheses of `compileCorrect`

- **Pinned hypotheses.** `compileCorrect` and the theorems of Compiler/Complements assume
  `S.Properties`, `S.SingleEvents`, `S.ReceptiveDeterminate`, defined in
  `lean/support/ExtSpecHypotheses.lean` with the text they had before the mirror refactor (maintainer
  decision M1), together with the minimal pre-refactor relations they mention (`MemInj`, `Val.Lessdef`,
  `Val.Inject`, `Memval.Inject`, `Mem.Inject`, `Mem.UnchangedOn`, `Mem.Extends`, `Mem.Wf`,
  `Senv.SymbolsInject`, ...) and their bridges to Rocq's (`Val.Lessdef_iff_lessdef`,
  `Val.Inject_iff_inject`, `Mem.inject_iff_Inject`, `Mem.extends_iff_Extends`,
  `Mem.unchanged_on_iff_UnchangedOn`, `Senv.SymbolsInject_iff_symbols_inject`, `Mem.wf_of_fields`, ...).
  `ExtSpec.Properties` requires, of both `external_functions_sem` and `inline_assembly_sem`:
  `ExtcallNextblock`, `ExtcallInjectWf`, `ExtcallPreservesWf`, `ExtcallWellTyped`, `ExtcallMaxPerm`,
  `ExtcallReadonly`, `ExtcallMemExtends`; `ReceptiveDeterminate` requires `ExtcallReceptive` and
  `ExtcallDeterm` at environments with `Senv.Wf`.
- **Relation with Rocq.** Rocq's `extcall_properties` (both axioms) imply `S.Properties`
  (`lean/support/EventsPropertiesBridge.lean`, `properties_of_extcall_properties`). The converse does
  not hold: Rocq's `ec_symbols_preserved` has no counterpart, and the passes transport external calls
  along an *equality* of symbol environments instead (`senv_preserved_eq`, `lean/support/SenvEq`).
- **Consequences over Rocq's relations.** `lean/support/ExtSpecProps.lean` (`Events.external_call_*_props`:
  `nextblock`, `valid_block`, `max_perm`, `readonly`, `well_typed_gen`, `well_typed`, `mem_extends`,
  `mem_inject_gen`) and `lean/support/ExtSpecTraceProps.lean` (`external_call_builtin_or_spec`,
  `trace_length`, `receptive`, `determ`, `match_traces`, `deterministic`, `ExternalCallDetermAt`). They
  state Rocq's `external_call_*` properties except: `external_call_mem_extends_props` has no
  `Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'` conjunct, and the receptiveness/determinacy
  lemmas take `Senv.Wf ge` (the pinned hypotheses give no more). The Rocq-named
  `Events.external_call_*` keep Rocq's statements over Rocq's section hypotheses.
  `lean/support/ValueAnalysisProps.lean` gives `ValueAnalysis.sound_step_props` (Rocq's `sound_step`
  under `hS`).
- **Satisfiability.** `lean/support/EventsDeterminacyWitness.lean`: `hypotheses_satisfiable` (no
  externals) and `hypotheses_satisfiable_with_input` (a `getchar` returning any `int`).
- **Interpreter.** Cexec takes an execution context `ExecCtx` (`ge`, `do_external_function`,
  `do_inline_assembly`) and four Lean-only soundness/completeness predicates over the C `genv`,
  taken only by the theorems that use them.

## 7. Executable definitions that differ from Rocq

Every kept non-Rocq body is a `BODY:` row of EXCEPTIONS.md with its reason; by kind:

| kind | definitions |
|---|---|
| representation (§1) | Integers (27, with `_rocq_body` equations), Floats (46), Maps `fold`/`fold1`/`tree_case`, Memory's Boolean guards (7), NeedDomain `NE.get`/`set` |
| positivity tests (§1.2) | Tailcall `is_return`/`transf_instr`, Cshmgen `make_funcall`, Inlining `shiftpos`, Cminortyping `def_env` |
| solver | Cminortyping `S.*` and RTLtyping `type_ros` ... `type_function` (port's unification solver) |
| extraction parameters (§5) | RTLgen `more_likely`, Inlining `inlining_info`/`should_inline`, SelectOp `symbol_is_relocatable`, Selection `compile_switch`, `if_conversion_heuristic`, `sel_program`, Archi `win64`, Compopts' ten accessors (two grouped rows), Compiler `CompCert's_passes` |
| same function, other text | Conventions1 `loc_result` (eta), Selection `sel_switch_int`, `sel_switch_long`; Events `extcall_memcpy_sem` (trusted text kept: the Boolean `zdivides al _ = true` for Rocq's `(al | _)`, the same propositions by `Coqlib.zdivides_iff_dvd`) |

Not counted as `BODY:` (Rocq's function, other Lean form): `Op.eval_operation` matches on `op` then
on the arguments (Rocq's two-column match times out Lean's equation lemmas); Asmgen's Lean-only
`error` adds the `Asmgen.` prefix and `assertion` is `checkEq`. The executable ports of OCaml oracles
under Rocq's parameter names (`RTLgen.more_likely`, `Selection.compile_switch`,
`Selection.if_conversion_heuristic`) carry `BODY:` rows; the Lean-only ones
(`Linearize.enumerateHeuristic`, `Selection.programSymbolIsRelocatable`) are outside the Rocq text.

## 8. Lean-only material

### 8.1 `CompCert/lean/exec/` (untrusted executable code)

S-expression codecs and loaders (`Sexp`, `Dump`, `Load`, `*Dump`, `*Load`, `X86_64OpDump/Load`,
`StateEq`), printers (`PrintCsyntax`, `Format`, `CFormat`, `X86AsmPrint*`), the interpreter driver
`Interp`, `SwitchCompile` (port of `Switchaux.ml`), `X86Certificate` (the certificate consumer
`compile`/`compileChecked`, `compileCorrect`, `compileCorrectOfLoad`, `compileCheckedCorrect`),
`CompositeEnvWf` (`CompositeEnv.Wf` and its decision procedure `wfCheck`, the run-time check of
`compileChecked`; always true since M5, kept so that `x86c`'s behaviour and the statements of
`X86Certificate` are unchanged; moved from `lean/support/MirrorEquiv/Ctypes` on 2026-12-08).
Each file starts with a module doc saying why it has no Rocq counterpart.

### 8.2 `CompCert/lean/support/` (proof support), the keep list

| module(s) | why it exists |
|---|---|
| `ExtSpecHypotheses`, `ExtSpecProps`, `ExtSpecTraceProps`, `EventsPropertiesBridge`, `EventsDeterminacyWitness` | the pinned hypotheses of `compileCorrect`, their consequences over Rocq's relations, the bridge from Rocq's `extcall_properties`, satisfiability (§6) |
| `MapsPositive`, `CSEPositive`, `CSEProgramPositiveProof`, `DeadcodePositive`, `InliningPositiveEnvProof`, `RTLProgramPositiveProof`, `RTLgenPositiveProof`, `RTLgenStmtPositiveProof`, `RTLgenBuiltinPositiveProof`, `RTLtypingPositiveProof` | positivity of keys, registers and nodes (`positive = Nat`, §1.2), consumed by the P3 premises and discharged in `driver/Compiler.lean` |
| `SenvEq`, `ValueAnalysisProps`, `AsmgenTranslOp` | shared proof helpers: equality of symbol environments; `ValueAnalysis.sound_step_props`; unfolding lemmas of `Asmgen.transl_op` (imported by Asmgenproof1, used by Asmgenproof1 and Asmgenproof; §12) |
| `Coinduction` | greatest fixed points for Rocq's `CoInductive` predicates (§1.7) |
| `IntegersPort`, `FSetAVL`, `MirrorSpecialize` | representation support: BitVec lemma library (§1.1); Rocq stdlib's FSetAVL for lib/FSetAVLplus; the `mirror_specialize` command of lib/Integers |
| `MirrorAlias` | the `mirror_alias` command, for the kept aliases of §2.5 |

Deleted by maintainer decision on 2026-12-08 (last present at commit bf5914d1b, kernel-replayed with
the full gates at 23f059ce5/bf5914d1b; `git show bf5914d1b:compcert-port/CompCert/lean/support/<F>.lean`):
`MirrorEquiv/*` (23 files, the equivalence evidence of §9), and the exact-trace cluster, which had no
user in the port and will live in the verifier: `SmallstepRecords` (the port's earlier Type-valued
simulation records, §10), `SmallstepExact`, `SemanticsExact`, `CstrategyExact` (receptiveness and
determinacy with trace equality), `ClightDeterminacy`, `RTLDeterminacy` (determinacy of Clight and RTL
under `ExternalCallDeterminate`, and its refutation `externalCallDeterminate_false`). The two
declarations of `MirrorEquiv/` that other modules used were moved first: `CompositeEnv.Wf`, `wfCheck`
and their lemmas to `lean/exec/CompositeEnvWf` (§8.1), `zdivides_iff_dvd` to lib/Coqlib (used by the
proofs of common/Events).

### 8.3 Lean-only declarations in mirror files

Private helpers sit just before their first use with a `-- Lean:` line (CONVENTIONS §3). Public
Lean-only declarations remain where other files use them; each is documented at its declaration. By
kind:

- representation API: the `Wrd` layer of Integers; Floats' bit-level helpers (`nan_pl`, `nanParts`,
  `quietNaN`, `truncToInt`, `exactInverseBits`, `compare`, `ofNative`); Memory's Boolean deciders and
  `access_default`, `perm_block_pos`; Maps' `ZTree`/`PTree_Properties` API; Regset,
  `IS`, `VSet` operations (§1.5); `Globalenvs.Senv.Wf`;
- functor packagings and instances (§3);
- oracle ports and their plumbing (§5): `Linearize.enumerateHeuristic`, `RTLgen.more_likely`'s
  helpers, `Selection.programSymbolIsRelocatable`, `loadWith`, `storeWith`, `SelectOp.addressingWith`,
  `Inlining.transfProgramWith`, Compiler's `OraclesP` section, `match_prog_CSE`,
  `TransfCSEPositiveLink`, `match_prog_unfold`;
- named intermediate objects used outside their file (each with a `-- Lean:` line naming its users):
  `RTL.regs` (Rocq's `rs##args`, several hundred proof sites), `Renumber.pnum`,
  `Csem.isCallCont`, `Cexec.worldOfTransition` (the interpreter), `ValueAnalysis` node-positivity
  predicates, `CSEdomain.GenvMatch`, `Cminor.evalBinop_shll/shrl/shrlu_of_ltu`,
  `Memdata.decodeVal_encodeVal`, `Deadcode.transferBuiltinArg`;
- conveniences: `Errors.res.map`, `assertion`; `AST.signature.mk'`; the `simp` projections
  `Globalenvs.Genv.toSenv_*` of `to_senv` (§12); Asm `Regset.init`/`set`,
  `RAX` ...; Selection's `Expr`/`Statement`/... abbreviations; `instance : Inhabited world`
  (Determinism, needed by the interpreter's `partial def mkWorld`).

Of these, `RTL.regs`, `Memdata.decodeVal_encodeVal` (Deadcodeproof), `Inlining.transfProgramWith`
(Compiler's `transf_c_program_match`, RTLProgramPositiveProof, tools/rtlinliningcheck) and the
`Inhabited world` instance were reviewed at the end of the refactor: each is used outside its file and
is kept. `CminorSel.semanticsSingleEvents`, used only by the deleted `SemanticsExact`, was deleted on
2026-12-08; `Cminor.semanticsSingleEvents`, `RTL.semanticsSingleEvents` and
`Cstrategy.semanticsWellBehaved`, whose other users were the deleted exact-trace modules, became
private helpers of their files (statements unchanged).

## 9. Trusted definitions that changed, and their former equivalence evidence

The trusted definitions (Csyntax/Csem, Ctypes/Cop, AST, Values, Memdata/Memtype/Memory, Events,
Globalenvs, Smallstep and x86 Asm, with what they read: x86 Conventions1, Machregs, Stacklayout,
x86_64/Archi, lib/Integers, lib/Floats, lib/Coqlib) changed during the refactor only by renames and
reorders, by the restoration of Rocq's proof fields (M5, M6), or by a change proved equivalent to the
former definition. The tiers T0/T1 check the executable behaviour independently (byte-identical
outputs).

The equivalence proofs were kept in `CompCert/lean/support/MirrorEquiv/<F>.lean` until commit
bf5914d1b (kernel-replayed with the full gates at 23f059ce5/bf5914d1b) and deleted by maintainer
decision on 2026-12-08. Retrieve one with
`git show bf5914d1b:compcert-port/CompCert/lean/support/MirrorEquiv/<File>.lean` (files: Asm, AST,
Builtins, Cexec, Clight, Cminor, Conventions1, Cop, Coqlib, Csem, Cshmgen, Ctypes, Events,
Globalenvs, Inlining, Machregs, Memdata, Memory, Memtype, Op, Smallstep, Stacklayout, Values). The
table records which definitions changed, per file, and the evidence as it stood at bf5914d1b: for
each changed definition, a theorem related it to its former text (a copy in namespace `Old` or with
prefix `old`, or written out in the statement), taken at the refactor base `f9f9abe60` unless the row
names a later commit; a copy called the definitions of other files under their current names, each
call closed by the callee's row (lib/Integers, lib/Floats and x86_64/Archi have no row: compared new
against new); a record that gained Rocq's proof fields was related to the former record, restricted to
its invariant, by a bijection with which the operations commute.

| file | former text | evidence at bf5914d1b (theorem names) | callees, chain to the base |
|---|---|---|---|
| Coqlib | base, written out (`zdivides_old`, `validAccess_old`) | `zdivides_eq_old` (equal for `p ≠ 0`), `zdivides_iff_dvd` (now in lib/Coqlib), `validAccess_eq_old` (the trusted use; alignments are never `0`) | none |
| AST | base, written out in the statements | `prog_defmap_eq`, `init_data_list_size_eq`, `transf_globvar_eq`, `transf_globdefs_eq`, `transform_partial_program2_eq`, `transf_partial_fundef_eq`, `ef_inline_eq` | none |
| Values | base, `Old` | `*_eq` for every changed operation (`Vzero_eq` ... `load_result_eq`), `has_type_iff`, `has_argtype_iff`, `has_rettype_iff`; value relations `lessdef_iff`, `inject_iff` | Integers, Floats, Archi (new against new); the other Values operations are compared in Op |
| Memdata | base, `Old`; `memval_inject` at df8c345a8 | `*_eq` for every changed definition (`size_chunk_eq` ... `decode_val_eq`), `memval_inject_iff` | Values, Coqlib; Integers, Floats, Archi (new against new); the df8c345a8 relation is over Values' copies of the base relations |
| Memtype | none in the base (no `MEM` module type); `Old.MEM` at df8c345a8 | bijection `toOld`/`ofOld` keeping every data field (`toOld_ofOld`, `ofOld_toOld`, `toOld_load`, ...) | the changed `Prop` fields through Values' `has_type_iff`, `has_rettype_iff`, `lessdef_iff`, `inject_iff` |
| Memory | base, `Old` (record, operations, `Wf`) | bijection with the well-formed old records (`toOld_wf`, `toOld_ofOld`, `ofOld_toOld`, `toOld_injective`), `*_eq` for every operation (`load_eq` ... `drop_perm_eq`), `Inject_iff_inject`, `Extends_iff_extends`, `UnchangedOn_iff_unchanged_on` | Memdata; lib/Maps (`PMap`, `ZMap`: no row, new against new) |
| Globalenvs | base, written out; records `OldSenv`, `OldGenv` | `public_symbol_eq`, `find_funct_eq`, `invert_symbol_eq`, `alloc_global_eq`; M6 bijections (`toOld_ofOld`, `ofOld_toOld`, `wf_iff_exists`) and commutation (`toOld_add_global`, `toOld_globalenv`, `toOld_to_senv`, `find_symbol_eq`, `find_def_eq`, ...) | Memory |
| Events | base for `EvalBuiltinArgs`; `KnownBuiltinSem` at df8c345a8 | `eventval_valid_eq` (written out), `eval_builtin_args_iff_old`, `known_builtin_sem_eq`, `builtin_or_external_sem_eq` | Builtins (its copies) |
| Builtins | base, `Old`, self-contained | bijection `toStd`/`ofStd`, `builtin_function_sig_eq`, `builtin_function_sem_eq`, `standard_builtin_table_eq`, `lookup_builtin_function_eq` | none (calls copies only) |
| Ctypes | base, `old` (record `OldComposite` and the functions over composite environments) | erasure `erase_injective`, `erase_range`; `Wf.of_env`, `wfCheck_true`, `buildCompositeEnv_wf`, `makeProgram_compEnv_wf` (these four now in lean/exec/CompositeEnvWf); the layout `*_eq` (`sizeof_eq`, `alignof_eq`, `field_offset_eq`, ...) on the erased environment | Coqlib; Maps, Archi (new against new) |
| Cop | base, `old` | `*_eq` for every operation (`classify_cast_eq`, `sem_cast_eq`, `bool_val_eq`, `sem_binarith_eq`, ...), `load_bitfield_iff`, `store_bitfield_iff` | Values, Memory; Integers, Floats (new against new) |
| Csem | base, `old`/`Old` | `select_switch_eq`, `find_label_eq`, `assign_loc_iff`, `bind_parameters_iff`, `rred_iff`, `imm_safe_iff`, `estep_iff`, `sstep_iff`, `step_iff`, `semantics_step_iff` | Cop, Ctypes, Values, Memdata, Memory, Coqlib |
| Clight | base, `old`/`Old` | `function_entry1_iff`, `function_entry2_iff`, `step_iff`, `step1_iff`, `step2_iff`, `initial_state_iff`, `semantics1_eq`, `semantics2_eq`, ... | as Csem |
| Cexec | base, `old` | `is_val_list_eq`, `do_assign_loc_eq`, `do_ef_memcpy_eq`, `do_external_eq`, `do_step_eq`, `*_decide` | the other interpreter functions, unchanged up to renames |
| Cshmgen, Cminor, Inlining (not trusted) | base: `old` (Cshmgen), `Old` (Cminor), the former definitions under their former names in `CompCert.Inlining` | `transl_statement_eq`, `transl_function_eq`, ...; `hasArgtypeList_iff`; `sim_*`, `cardinal_eq_postorder`, `transf_function_eq`, `transfProgramWith_eq` | Cshmgen's helpers changed only by renames and definitionally equal spellings (checked by T0/T1, no theorem); Cminor over Values' copy of `hasArgtype`; Inlining shares the pure helpers (`sros_eq_old`) |
| Conventions1, Machregs, Stacklayout | a968a491d^ (the base definitions; only an import line differs) | `*_eq` for every changed body (`loc_arguments_eq`, `loc_result_eq`, `destroyed_at_call_eq`, `mreg_type_eq`, `make_env_eq`, ...) | Machregs, Coqlib; Locations (no row: new against new) |
| Op | base, `Old`, including the former helpers (`intBinary`, `floatAddX86`, ...), so these calls are copy against copy | `eval_condition_eq`, `eval_addressing_eq`, `eval_operation_eq`, `eval_operation_refines` (the new semantics is partial on `Ofloatofint`, `Osingleofint`, `Ofloatoflong`, `Osingleoflong`, where the old one returned `Vundef`: a refinement); the Values operations against the copied helpers (`longofintu_eq`, `intoffloat_eq`, ...) | Values, Memory, Globalenvs; Floats, Integers, Archi (new against new) |
| Asm | 86b0a423f, an intermediate commit where Asm already called Values' operations instead of the base helpers (`Val.longofintu` for `X86_64.longOfIntu` in `Pmovzl_rr`, ...); `step` at df8c345a8 (`OldStep.step`) | `eval_addrmode_eq`, `eval_testcond_eq`, `compare_ints_eq`, `compare_longs_eq`, `exec_instr_eq`, `undef_caller_save_regs_eq`, `data_preg_eq`, `initial_state_iff`, `extcall_arguments_iff`, `step_iff` | to the base: Op (`longofintu_eq`, `intoffloat_eq`, ... relate the Values operations to the copies of the base helpers, which the `Old` copies call), Conventions1, Machregs, Stacklayout; `step_iff` through Events' `eval_builtin_args_iff_old` |
| Smallstep | no copy | `csem_*`, `asm_*`: the components of the new semantics records unfold, by `rfl`, to the relations that the former record observed (new against new) | the former record-level statement: `lean/support/SmallstepRecords` at bf5914d1b (`star_iff_Star`, `plus_iff_Plus`, `safe_iff_Safe`, `BackwardSimulation.backward_simulation`, `BackwardSimulation.ofBackward`); `compileCorrect_backward_simulation` restated `compileCorrect` and added no evidence; `backward_simulation` and its components are compared with Rocq's text directly (§10) |

## 10. The end-to-end theorems (decision C3)

`X86Certificate.compileCorrect`, `compileCorrectOfLoad` and `compileCheckedCorrect` all conclude Rocq's
`Prop` `Smallstep.backward_simulation (Csem.semantics S source.prog) (Asm.semantics S target)`, with the
same `ExtSpec` hypotheses (maintainer decision C3: the former Type-valued `compileCorrect_old` is
deleted). The port's earlier Type-valued records (`Star`, `Plus`, `Safe`, `SingleEvents` with their
`_iff` bridges to Rocq's, `ForwardSimulation`, `BackwardSimulation` and its recovery
`BackwardSimulation.ofBackward` from Rocq's `backward_simulation`) were removed with
`lean/support/SmallstepRecords` and the exact-trace modules on 2026-12-08 (§8.2; at bf5914d1b).

## 11. Per-file notes on proof structure

What a line-by-line reader of a proof file meets besides the conventions above. Private helpers are
not listed one by one (`coverage.py -v` lists them).

| file | notes |
|---|---|
| backend/Tailcallproof | `transf_step_correct` dispatches to private per-instruction lemmas returning `StepSimulationResult`; `transf_program_correct` by `forward_simulation_opt` |
| backend/Renumberproof, CleanupLabelsproof, Debugvarproof, Tunnelingproof, Linearizeproof | Rocq's structure; Tunnelingproof's `tunnel_step_correct` through `StepSimulationResult` and `U.repr` lemmas restated over the abbreviations; Linearizeproof's REACH with the `pc = 0` disjunct (§1.2) |
| backend/Cminor | `eval_funcall`/`exec_stmt` a `mutual` inductive; `eval_funcall_exec_stmt_steps` by mutual structural recursion (the `Scheme`s are `omitted` rows) |
| backend/CminorSel, RTLgenproof | mutual `Scheme`s replaced by Lean's recursors (`CminorSel.eval_expr.rec`); `transl_expr_correct`/`_exprlist_`/`_condexpr_` one induction |
| backend/RTLgenspec, Inliningspec | `monadInv` replaced by `bind_inversion`/`bind2_inversion` and inversion helpers; Inliningspec's `expand_cfg_spec` is a recursive theorem (`termination_by size_fenv fe`, Rocq's well-founded induction) |
| backend/Inliningproof | `step_simulation` dispatches to private `step_sim_*` lemmas |
| backend/Deadcodeproof | private `step_simulation_gen` under `RegsOk`, discharged by `StatePositive` or the invariant `StateDefault` |
| backend/Constpropproof, CSEproof | per-instruction private lemmas; CSEproof's `analysis_correct_*` over the basic-block solver |
| backend/Unusedglobproof | `used_globals_sound` by `PrimIter.iterate_prop` (Rocq's proof) |
| backend/Allocproof, Stackingproof | private per-case step lemmas, generic over the target environment; Allocproof's FSet facts through private `select_loc_*_iff` |
| backend/SelectDivproof, x86/SelectOpproof, SelectLongproof | Rocq's theorems derived from private `Old` blocks (the previous port's proofs of the smart constructors), at the top of the file; every `Old` declaration is private |
| x86/CombineOpproof, ConstpropOpproof | private proof steps (`ADAPTATIONS O3`/`O4` in comments: generic environment, projections, old-body equations `combine_*_eq_old`) |
| backend/Asmgenproof0, x86/Asmgenproof1, Asmgenproof | Rocq's statements in Rocq's `∀ …, P → Q` form (Asmgenproof1's `ge fn` leading, §4); `match_states` with Rocq's binder and premise names; rule-by-rule private lemmas (`LabelRes`, macro `finishLabelRes` instead of `TailNoLabel`) |
| cfrontend/ClightBigstep | `exec_stmt_eval_funcall_steps` by two private mutually structurally recursive theorems (the `Scheme`s are `omitted` rows); `evalinf_funcall_forever` (Rocq's `cofix`) through a private coinduction principle of the `forever_N_plus` case of Smallstep's fixed point |
| cfrontend/Initializersproof | `transl_init_rec_sound` (Rocq: `exec_init_scheme`, `omitted` row) through the recursors `exec_init.rec`, `exec_init_array.rec`, `exec_init_struct.rec` with private motives; `constval_rvalue`/`constval_lvalue` a `mutual` pair |
| cfrontend/Cstrategy, Cexec | mutual induction principles (`context_ind2`, `expr_ind2`, `eval_expression_ind5`, ...) as theorems from recursors |
| cfrontend/Cshmgenproof | proofs by monotonicity in the composite environment (private `sizeof_mono` ... `transl_function_mono`); section CONSTRUCTORS with implicit `e le m` and implicit lemma binders (§4) |
| cfrontend/Cminorgenproof | private variants with the positivity of identifiers next to the Rocq lemmas they serve |
| cfrontend/SimplExprspec, SimplExprproof | `Combined Scheme`s are recursors with both motives (`omitted` rows); meets-spec by one private mutual recursion |
| cfrontend/SimplLocalsproof | pairs of lemmas for Rocq's mutual ones; `match_alloc_variables` and `match_envs_alloc_variables` with the P3 hypothesis, generic or hypothesis-free forms private (`match_envs_alloc_variables_np` for the function entry, where the names are not known to be positive) |
| common/Separation | setoid rewriting replaced by `massert_eqv_trans` chains and the morphism theorems |
| common/Behaviors | `cofix` proofs through `forever_*_coind` and `GreatestFixedPoint.coinduct` |

## 12. Known residual differences

Differences found at the end of the refactor that a code change could remove; none affects a
statement of `compileCorrect` or the executable behaviour. Listed so that they are not lost.

1. x86/Asmgen: the constructors of `extcond` keep the previous port's names `base`, `or`, `and` (Rocq:
   `Cond_base`, `Cond_or`, `Cond_and`; EXCEPTIONS `lean-name` rows), used in Asmgen, Asmgenproof1 and
   Asmgenproof terms.
2. backend/SelectDiv `isPower2LongShift` and backend/SplitLong `mullimm` compute Rocq's
   `Int64.is_power2'` from `Int64.is_power2`, although lib/Integers has `Int64.is_power2'`: a non-Rocq
   body without a `BODY:` row.
3. x86/Conventions1 `typSubtype` is a copy of AST's `subtype` (backend/Lineartyping relates them,
   `typSubtype_eq`).
4. backend/CSEdomain `GenvMatch` is a Lean-only form of ValueDomain's `genv_match`, which is mirrored;
   Rocq's CSE lemmas could be stated over `genv_match` directly.
5. backend/NeedDomain `genv_match_vars_inj` derives from `genv_match` what the restored field
   `Genv.genv_vars_inj` gives directly.
6. lib/Floats `quiet_nan_64_payload`/`quiet_nan_32_payload` could take Rocq's body now that lib/Zbits has
   `P_mod_two_p` (EXCEPTIONS `BODY:` rows).
7. backend/Selection `sel_switch_int`/`sel_switch_long` write `Wrd.repr 32 n`/`Wrd.repr 64 n` where Rocq
   writes `Int.repr n`/`Int64.repr n` (the same functions; they keep `BODY:` rows for the text).
8. Public Lean-only conveniences of the previous port still used by proofs: `Deadcode.transferBuiltinArg`
   (Rocq's `transfer_builtin_arg` with the arguments in the old order, Deadcodeproof);
   `Mach.ReturnAddressOffset`, `Mach.reglist`, `Mach.Regset.getSetOther`; `Renumber.pnum` (the same
   definition as Rocq's `Renumberproof.pnum`, used by lean/support/RTLProgramPositiveProof);
   `SelectOp.addressingWith`, whose relocation predicate is unused; `Deadcode.ProgramPositive`, used only
   by lean/support/CSEProgramPositiveProof.
9. Comments that record provenance rather than state (track names, "wave D") remain in some
   lean/support module docs.
10. Opens (§2.6): the 44 partially restored `open` lists could be completed by qualifying the ambiguous
    use sites (mostly AST's `transf_fundef`, `Tint`/`Internal`, LTL's `code`), and lib/Parmov could
    import and open `Axioms` (Rocq's `env_ext` is `@extensionality reg val`; the port uses `funext`); the
    users of `RTL.regs` could switch to Registers' `##` notation.
11. lean/support/AsmgenTranslOp declares the unfolding lemmas `translOp_*` in the mirror namespace
    `CompCert.Asmgen` (144 qualified uses `Asmgen.translOp_*` in x86/Asmgenproof1 and Asmgenproof); not
    moved.
12. common/Globalenvs: `Genv.toSenv_findSymbol`, `toSenv_publicSymbol`, `toSenv_invertSymbol`,
    `toSenv_blockIsVolatile`, `toSenv_nextBlock` are public camelCase Lean-only `simp` lemmas in a
    trusted file (§8.3); Rocq-style names would follow §2.
13. Private copies of library lemmas at fixed widths: common/Memory (`Int.sign_ext_zero_ext` at widths 8
    and 16), common/Memdata (`Int.zero_ext_idem`, `sign_ext_idem`, `sign_ext_zero_ext`), cfrontend/Ctyping
    (the widening lemmas of lib/Integers at width 32).
14. backend/Locations: `OrderedTyp` is defined directly, not as Rocq's `OrderedIndexed(IndexedTyp)` of
    lib/Ordered.
15. backend/Selection `sel_stmt`: previous-port pattern-variable names (`address value` for Rocq's
    `addr rhs`) and the argument order `relocatable`, `known` before Rocq's `ki` (§4).
16. cfrontend/Cshmgenproof, section CONSTRUCTORS (about 28 lemmas): implicit section variables `e le m`
    and implicit lemma binders before the colon (§4); Rocq's explicit binders would change every call
    site of the file.

## Appendix: entry codes of former versions of this file

Lean comments and older documents cite these codes; each now refers to the section given.

| code | subject | section |
|---|---|---|
| A1, A2, E1, E2 | machine integers, Ptrofs = Int64, Integers, Zbits | 1.1 |
| A3, D2 | `positive = Nat`, positivity premises | 1.2 |
| A4, F1 (floats) | floats | 1.3 |
| A5 | restored proof fields | 1.6, 9 |
| A6 | core-name clash rule | 2.1 |
| A7 | integer division | 1.8 |
| A8 | names verbatim, keyword clashes | 2.2 |
| A9 | comments | CONVENTIONS §6 |
| B1 | coinduction | 1.7 |
| B2–B10 | fuel, `partial def`, `Decidable`, `res`, `String`, `name_of_function`, x86-only, printf, `termination_by` | 1.8, 1.5, DESIGN §9 |
| C1–C13 | planned items of the survey (all done) | 1, 3, 4 |
| D1 | Coqlib prelude | 1.2, 2.5 |
| D3, D4 | sumbool, binders | 1.8, 4 |
| D5, C7 | Maps | 1.4 |
| D6 | Lattice | 3 |
| D7, D8 | Tailcall, Tailcallproof | 7, 1.2, 11 |
| E3, X1 | Archi | 5 |
| F1–F6 (librest) | Iteration, Ordered, IntvSets, UnionFind, Postorder, Kildall | 1.5, 1.8, 3 |
| F1–F12 (common), V1–V3 | Errors, Switch, Smallstep, AST, Linking, Unityping, Globalenvs, Events, Builtins, Separation, Behaviors, Determinism, Values, Op | 1.6, 1.7, 3, 6, 9, 11 |
| F1, F2 (cfront) | Csyntax/Csem, Clight | 4, 9 |
| X2–X11 | x86 definition files (Builtins1, Machregs, Conventions1, Stacklayout, CombineOp, NeedOp/ValueAOp, SelectOp/SelectLong/ConstpropOp, Asm, Asmgen) | 3, 4, 5 (X9: `symbol_is_relocatable`), 9 |
| BD1–BD27 | backend definition files (Registers ... Inlining) | 1.5, 3, 5 (BD11: `enumerate_aux`; BD26: `more_likely`; BD27: inlining parameters), 7 |
| S1–S5, LP1, F-asmgen1–6 | small pass proofs, linking form, Asmgen proofs | 4 (Linking instances), 11 |
| AN-N1, AN-V1, AN-V2 | NeedDomain, ValueDomain, ValueAnalysis | 1.2, 3, 6 |
| CFP-A1 … CFP-F1 | Cstrategy, Cexec, Cshmgen(proof), Cminorgen(proof) | 4, 6, 11 |
| AL1–AL3 | FSetAVLplus, Allocation, `OrderedLoc.compare` | 1.5, 3, 5 |
| O1–O8 | optimisation proofs (Deadcode, Constprop, ConstpropOp, CombineOp, CSE, Inliningspec, Inliningproof, Unusedglob) | 1.2, 11 |
| AS1–AS3 | Lineartyping, Stackingproof, Allocproof | 1.2, 11 |
| SP1–SP6, SF1–SF4 | Select*proof, typing files, Selectionproof, SplitLongproof, RTLgenspec/proof | 1.2, 3, 4, 11 |
| SX1–SX5 | SimplExpr*, SimplLocals* | 1.2, 4, 11 |
| DR1–DR4 | Compopts, P16 sweep, Compiler, Complements | 4, 5 |
| WD1–WD3 | hypotheses of `compileCorrect`, import hygiene, x86 operator proofs | 6, 8 |
| WL1 | public Lean-only declarations | 8.3 |
