# Mirror exceptions: Rocq declarations not ported, or ported under another name or with another body

This file lists, per Rocq file, the declarations whose Lean counterpart departs from the default
rule "same name, in the file's namespace `CompCert.<F>`, with Rocq's body" (CONVENTIONS.md §3, §9,
C1). Systematic differences (representations, positivity premises, sections, extraction parameters)
are in ADAPTATIONS.md; how to read a Lean file next to its Rocq file is in READING.md.

Only the table rows whose first cell is a Rocq file are machine-read, by `tools/mirror/coverage.py`
(format: `tools/mirror/README.md`, "EXCEPTIONS.md format"):

- `omitted`: no Lean counterpart; excluded from the coverage denominator;
- `lean-name <FullName>`: the counterpart has another full name;
- `namespace <NS>`: a Rocq module maps to that Lean namespace;
- `stub`: the whole file is a stub by design;
- `body`, or any row whose reason starts with `BODY:`: a definition that keeps a non-Rocq body
  (CONVENTIONS C1); the reason says what differs and why the two agree or why the Lean body stays.

Per-file numbers (coverage, order, Lean-only declarations, `BODY:` counts) are generated in
`docs/mirror/STATUS.md`; this file does not repeat them. A Rocq file with no row below has every
name ported, in order, with Rocq's bodies.

## Stubs

Rocq files with no Lean content: the mirror file holds the Rocq header and a module doc giving the
reason (CONVENTIONS §1).

| rocq file | declaration | action | reason |
|---|---|---|---|
| lib/BoolEqual.v | * | stub | Rocq tactics generating Boolean equalities; Lean derives them (`deriving DecidableEq`, `BEq`) |
| lib/Decidableplus.v | * | stub | Lean core's `Decidable` class and `decide` replace the type classes and reflection tactics |
| lib/IEEE754_extra.v | * | stub | Flocq extensions (real-number semantics of `binary_float`: `B2R`, `round`, `Bconv`, `BofZ`, `ZofB`, ...); no Flocq in the port (ADAPTATIONS.md, floats); the one ported declaration is the pure `Z` definition `int_round_odd`, the subject of `Floats.v`'s `Float32.int_round_odd_plus` |
| common/Subtyping.v | * | stub | not used on the x86-64 path (no Rocq file of the x86_64 configuration requires it) |
| x86/extractionMachdep.v | * | stub | Rocq extraction directives, no logical content; Lean has no extraction |

## lib/

### lib/Maps.v

The port keeps the three-constructor radix tree `Leaf | Node l o r` (maintainer decision: representations
are kept; ADAPTATIONS.md, "Maps"); the omitted names all belong to Rocq 3.17's canonical trees `tree'`.
The statement differences (no `not_trivially_empty` premise in `tree_ind`, positivity premises `0 < i`,
the `(mask, acc)` path encoding of `xelements`) are adaptations.

| rocq file | declaration | action | reason |
|---|---|---|---|
| lib/Maps.v | PTree.tree', PTree.tree'.Node001, PTree.tree'.Node010, PTree.tree'.Node011, PTree.tree'.Node100, PTree.tree'.Node101, PTree.tree'.Node110, PTree.tree'.Node111, PTree.tree'_ind, PTree.tree.Nodes | omitted | the type of nonempty canonical trees and the injection `Nodes`; the Lean file has `PTree` (= `tree` = `t`) with the constructors `Leaf`/`Node` |
| lib/Maps.v | PTree.tree.Empty | lean-name CompCert.Maps.PTree.Leaf | the empty tree is the constructor `Leaf`; the smart constructor `Node` is played by the constructor `Node` |
| lib/Maps.v | PTree.get', PTree.set0, PTree.set', PTree.rem', PTree.remove', PTree.gss0, PTree.gso0 | omitted | operations and lemmas on `tree'`, merged into `get`, `set`, `remove` (the port's definitions) |
| lib/Maps.v | PTree.tree_rec', PTree.tree_rec2', PTree.tree_ind', PTree.beq', PTree.map1' | omitted | recursion on `tree'`, merged into `tree_case`, `tree_rec`, `tree_rec2`, `tree_ind`, `beq`, `map1` (each a match on `Leaf`/`Node l o r` instead of Rocq's 7 `tree'` constructors) |
| lib/Maps.v | PTree.tree'_not_empty, PTree.extensionality_empty, PTree.extensionality | omitted | `tree'_not_empty` is about `tree'` (omitted) and its analogue for `Node l o r` is false (`Node Leaf none Leaf` has no binding); `extensionality_empty`/`extensionality` are **false** for three-constructor trees (`Node Leaf none Leaf` ≠ `Leaf`, same bindings); the Rocq consequences (`gsident`, `set2`, `elements_extensional`, `combine_commut`, `xelements_empty`, `elements_canonical_order'`) are proved directly; no Rocq file outside Maps uses `extensionality` |
| lib/Maps.v | PTree.fold', PTree.fold'_xelements', PTree.fold1', PTree.fold1'_xelements' | omitted | traversals of `tree'`; `fold`/`fold1` are the port's definitions through `elements` (downstream proofs unfold them); `fold_spec`/`fold1_spec` hold by `rfl` |
| lib/Maps.v | PTree.fold, PTree.fold1 | body | BODY: Rocq's bodies traverse `tree'` with `fold'`/`fold1'` (omitted); the Lean bodies are the right-hand sides of Rocq's `fold_spec`/`fold1_spec` (`List.foldl` over `elements`), which hold by `rfl`; downstream proofs unfold them |
| lib/Maps.v | PTree.tree_case | body | BODY: Rocq's body matches `Empty` and the 7 `Nodes` constructors of `tree'`; the Lean body matches `Leaf`/`Node l o r` (three-constructor trees); `unroll_tree_case` (Rocq's equation) and the premise-free `tree_case_Node` hold by `rfl` |

### lib/Integers.v

Machine integers are `BitVec w` (maintainer decision; ADAPTATIONS.md, "Machine integers"). The functor
body `Make` is the generic namespace `CompCert.Wrd` over the width; `Int`, `Int64`, `Byte`, `Ptrofs` are
its specialisations at `CompCert.*` (core-name clash rule). The `body` rows are the definitions that keep
the native `BitVec` operation; each has Rocq's body as an equation theorem `<name>_rocq_body` (the
Lean-only blocks at the end of `Make` and of `Int64` in `lib/Integers.lean`).

| rocq file | declaration | action | reason |
|---|---|---|---|
| lib/Integers.v | Make | namespace CompCert.Wrd | the functor `Make(WS: WORDSIZE)` is the port's generic namespace `Wrd`, over the width `w` (ADAPTATIONS.md E1) |
| lib/Integers.v | Make.int.mkint | lean-name CompCert.Wrd.mkint | `int` is `Wrd w` (`BitVec w`, maintainer decision); `mkint` is a definition (E1) |
| lib/Integers.v | Make.int.intval | lean-name CompCert.Wrd.intval | the field `intval` is a definition on `BitVec w` (E1) |
| lib/Integers.v | Make.int.intrange | lean-name CompCert.Wrd.intrange | the field `intrange` is a theorem on `BitVec w` (E1) |
| lib/Integers.v | comparison.Ceq | lean-name CompCert.Comparison.Ceq | `comparison` abbreviates the port's inductive `CompCert.Comparison` (constructors exported, E1) |
| lib/Integers.v | comparison.Cne | lean-name CompCert.Comparison.Cne | as `Ceq` |
| lib/Integers.v | comparison.Clt | lean-name CompCert.Comparison.Clt | as `Ceq` |
| lib/Integers.v | comparison.Cle | lean-name CompCert.Comparison.Cle | as `Ceq` |
| lib/Integers.v | comparison.Cgt | lean-name CompCert.Comparison.Cgt | as `Ceq` |
| lib/Integers.v | comparison.Cge | lean-name CompCert.Comparison.Cge | as `Ceq` |
| lib/Integers.v | WORDSIZE.wordsize | omitted | the `Parameter` is the index `w` of `class WORDSIZE (wordsize : Nat)`; the functor body `Make` is generic over it (ADAPTATIONS E1) |
| lib/Integers.v | Make.unsigned, Make.signed, Make.zero, Make.one, Make.mone | body | BODY: `BitVec` representation (`toNat`, `toInt`, `0`, `1`, `allOnes`); equations `Wrd.unsigned_rocq_body`, `signed_rocq_body`, `zero_rocq_body`, `one_rocq_body`, `mone_rocq_body` |
| lib/Integers.v | Make.eq, Make.lt, Make.ltu | body | BODY: `BitVec`/`decide` comparisons; equations `Wrd.eq_rocq_body`, `lt_rocq_body`, `ltu_rocq_body` |
| lib/Integers.v | Make.neg, Make.add, Make.sub, Make.mul | body | BODY: native `BitVec` arithmetic; equations `Wrd.neg_rocq_body`, `add_unsigned` (Rocq's lemma), `sub_rocq_body`, `mul_rocq_body` |
| lib/Integers.v | Make.and, Make.or, Make.xor | body | BODY: native `BitVec` bitwise operations; equations `Wrd.and_rocq_body`, `or_rocq_body`, `xor_rocq_body` |
| lib/Integers.v | Make.modu | body | BODY: tests the divisor first (same function, `x mod 0 = x`); equation `Wrd.modu_rocq_body` |
| lib/Integers.v | Make.shl, Make.shru, Make.shr | body | BODY: amount tested against the word size, then `BitVec` shift (Rocq's body is not computable for large amounts); equations `Wrd.shl_rocq_body`, `shru_rocq_body`, `shr_rocq_body` |
| lib/Integers.v | Make.rol, Make.ror | body | BODY: `BitVec` shifts by `unsigned y mod w`; equations `Wrd.rol_rocq_body`, `ror_rocq_body` (Rocq's `let n` unfolded) |
| lib/Integers.v | Make.zero_ext, Make.sign_ext | body | BODY: the port's form (`unsigned x mod 2^n`, low `n` bits read as signed), unfolded in 76 places of port proofs; equations `Wrd.zero_ext_rocq_body`, `sign_ext_rocq_body` |
| lib/Integers.v | Make.is_power2 | body | BODY: the port's test `n ≠ 0 ∧ n &&& (n - 1) = 0` with `Nat.log2`; equation `Wrd.is_power2_rocq_body` |
| lib/Integers.v | Int64.shl', Int64.shru', Int64.shr' | body | BODY: amount tested against 64 first, as `shl`; equations `Int64.shl'_rocq_body`, `shru'_rocq_body`, `shr'_rocq_body` |

### lib/Floats.v

Floats are IEEE bit patterns computed by bit-level code and Lean's IEEE model; Flocq is not available
(ADAPTATIONS.md, "Floats"). The `omitted` rows are the theorems whose proofs need Flocq's real-number
semantics; the `BODY:` rows are the operations implemented without Flocq.

| rocq file | declaration | action | reason |
|---|---|---|---|
| lib/Floats.v | Float | namespace CompCert.Float | core-name clash rule (ADAPTATIONS A6) |
| lib/Floats.v | Float32 | namespace CompCert.Float32 | core-name clash rule (ADAPTATIONS A6) |
| lib/Floats.v | integer_representable_n | omitted | Flocq: `integer_representable` (IEEE754_extra) is a statement about real numbers |
| lib/Floats.v | Float.fma, Float32.fma | omitted | `Bfma`: no x86 builtin or instruction uses `fma` (the x86 platform builtins are `fmin`/`fmax`) and the bit-level layer has no exactly rounded fused operation; `fma_nan_1`/`fma_nan` are ported |
| lib/Floats.v | Float.from_parsed, Float32.from_parsed | omitted | `Bparse`: used only by the extracted front end (literal parsing, before Csyntax), outside the port |
| lib/Floats.v | Float.of_intu_of_int_2, Float.of_intu_of_int_3, Float.to_intu_to_int_1, Float.to_intu_to_int_2 | omitted | Flocq real-number semantics of `add`/`sub`/`cmp` (`BofZ_plus`, `BofZ_minus`, `BofZ_exact`, `Bcompare_correct`, `ZofB_range_minus`); would need a rounding theory of Lean's IEEE model |
| lib/Floats.v | Float.split_bits_or, Float.from_words_value, Float.from_words_eq, Float.of_intu_from_words, Float.of_int_from_words | omitted | Flocq: `split_bits`, `B2R`, `BofZ_exact`, `BofZ_minus` |
| lib/Floats.v | Float.split_bits_or', Float.from_words_value', Float.from_words_eq', Float.of_longu_from_words, Float.of_long_from_words | omitted | Flocq: `split_bits`, `B2R`, `BofZ_representable`, `BofZ_plus`, `BofZ_minus` |
| lib/Floats.v | Float.of_longu_decomp, Float.of_long_decomp | omitted | Flocq: `BofZ_mult`, `BofZ_plus`, `integer_representable` |
| lib/Floats.v | Float.of_longu_of_long_2 | omitted | Flocq: `BofZ_round_odd`, real-number `Bmult` |
| lib/Floats.v | Float32.of_int_double | omitted | Flocq: `BofZ_exact`, `Bconv_BofZ` |
| lib/Floats.v | Float32.of_long_round_odd, Float32.of_longu_double_1, Float32.of_longu_double_2, Float32.of_long_double_1, Float32.of_long_double_2 | omitted | Flocq's round-to-odd and conversion theorems (`BofZ_round_odd`, `Bconv_BofZ`) on real numbers |
| lib/Floats.v | quiet_nan_64_payload | lean-name CompCert.Floats.quiet_nan_64_payload | BODY: the port's `(p ||| 2^51) &&& (2^52-1)` instead of `Z.to_pos (P_mod_two_p (Pos.lor p 2^51) 52)`: the same number (`P_mod_two_p x 52` is `x mod 2^52`, nonzero since bit 51 is set); no equation lemma is stated |  |  | 2^51) &&& (2^52-1)` instead of `Z.to_pos (P_mod_two_p (Pos.lor p 2^51) 52)` (the same number); Zbits has no lemma on `P_mod_two_p` yet |
| lib/Floats.v | quiet_nan_32_payload | lean-name CompCert.Floats.quiet_nan_32_payload | BODY: as `quiet_nan_64_payload`, 23 bits |
| lib/Floats.v | Float.cons_pl | lean-name CompCert.Float.cons_pl | BODY: `if is_nan x then nanParts x :: l else l` for Rocq's `match x with B754_nan s p _ => ...` (ADAPTATIONS F1) |
| lib/Floats.v | Float32.cons_pl | lean-name CompCert.Float32.cons_pl | BODY: as `Float.cons_pl` |
| lib/Floats.v | Float.zero | lean-name CompCert.Float.zero | BODY: Flocq's `B754_zero`, `Bopp`, `Babs`, `Bsqrt`, `Bplus`, `Bminus`, `Bmult`, `Bdiv`, `Bcompare`, `Bconv`, `ZofB_range`, `BofZ`, `bits_of_b64`, `b64_of_bits`, `Bexact_inverse` have no Lean counterpart: bit-level code or Lean's IEEE model (ADAPTATIONS F1; T1 float campaigns); `mul`/`div`/`of_int` add the computational shortcuts of F1; Rocq's body of `of_int` is the theorem `Float.of_int_eq` |
| lib/Floats.v | Float.neg | lean-name CompCert.Float.neg | BODY: see `Float.zero` |
| lib/Floats.v | Float.abs | lean-name CompCert.Float.abs | BODY: see `Float.zero` |
| lib/Floats.v | Float.sqrt | lean-name CompCert.Float.sqrt | BODY: see `Float.zero` |
| lib/Floats.v | Float.add | lean-name CompCert.Float.add | BODY: see `Float.zero` |
| lib/Floats.v | Float.sub | lean-name CompCert.Float.sub | BODY: see `Float.zero` |
| lib/Floats.v | Float.mul | lean-name CompCert.Float.mul | BODY: see `Float.zero` |
| lib/Floats.v | Float.div | lean-name CompCert.Float.div | BODY: see `Float.zero` |
| lib/Floats.v | Float.compare | lean-name CompCert.Float.compare | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_single | lean-name CompCert.Float.of_single | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_single | lean-name CompCert.Float.to_single | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_int | lean-name CompCert.Float.to_int | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_intu | lean-name CompCert.Float.to_intu | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_long | lean-name CompCert.Float.to_long | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_longu | lean-name CompCert.Float.to_longu | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_int | lean-name CompCert.Float.of_int | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_intu | lean-name CompCert.Float.of_intu | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_long | lean-name CompCert.Float.of_long | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_longu | lean-name CompCert.Float.of_longu | BODY: see `Float.zero` |
| lib/Floats.v | Float.to_bits | lean-name CompCert.Float.to_bits | BODY: see `Float.zero` |
| lib/Floats.v | Float.of_bits | lean-name CompCert.Float.of_bits | BODY: see `Float.zero` |
| lib/Floats.v | Float.exact_inverse | lean-name CompCert.Float.exact_inverse | BODY: see `Float.zero` |
| lib/Floats.v | Float32.zero | lean-name CompCert.Float32.zero | BODY: as for `Float`; `to_int` & co. are `Float.to_int (to_double f)` (Rocq's `to_int_double`, hence those theorems by `id`), `of_intu` is `Float.to_single (Float.of_intu n)` (Rocq's `of_intu_double`); Rocq's body of `of_int` is the theorem `Float32.of_int_eq` |
| lib/Floats.v | Float32.neg | lean-name CompCert.Float32.neg | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.abs | lean-name CompCert.Float32.abs | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.sqrt | lean-name CompCert.Float32.sqrt | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.add | lean-name CompCert.Float32.add | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.sub | lean-name CompCert.Float32.sub | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.mul | lean-name CompCert.Float32.mul | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.div | lean-name CompCert.Float32.div | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.compare | lean-name CompCert.Float32.compare | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.to_int | lean-name CompCert.Float32.to_int | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.to_intu | lean-name CompCert.Float32.to_intu | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.to_long | lean-name CompCert.Float32.to_long | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.to_longu | lean-name CompCert.Float32.to_longu | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.of_int | lean-name CompCert.Float32.of_int | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.of_intu | lean-name CompCert.Float32.of_intu | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.of_long | lean-name CompCert.Float32.of_long | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.of_longu | lean-name CompCert.Float32.of_longu | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.to_bits | lean-name CompCert.Float32.to_bits | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.of_bits | lean-name CompCert.Float32.of_bits | BODY: see `Float32.zero` |
| lib/Floats.v | Float32.exact_inverse | lean-name CompCert.Float32.exact_inverse | BODY: see `Float32.zero` |

## common/

### common/Memtype.v, common/Memory.v

`Module Mem <: MEM` is the namespace `CompCert.Mem`. The `BODY:` rows are the operations whose guard is
the port's Boolean (`Mem.permb`, `Mem.rangePerm`, `Mem.validAccess`) where Rocq tests the decider of the
`Prop` (`perm_dec`, `range_perm_dec`, `valid_access_dec`). The two agree (`Mem.permb_iff`,
`Mem.rangePerm_iff`, `Mem.validAccess_iff`; the `Decidable` instances are `decidable_of_iff` of the
Booleans). The Boolean guards are kept: they are the interpreter's executable tests, and the memory proofs
rewrite with them.

| rocq file | declaration | action | reason |
|---|---|---|---|
| common/Memtype.v | MEM.extends | lean-name CompCert.Memtype.MEM.«extends» | `extends` is a Lean keyword |
| common/Memory.v | Mem | namespace CompCert.Mem | `Module Mem <: MEM` is the namespace `CompCert.Mem` (importers write `Mem.load`, as in Rocq; ADAPTATIONS.md) |
| common/Memory.v | Mem.extends | lean-name CompCert.Mem.«extends» | `extends` is a Lean keyword (an `abbrev` of the record `extends'`, as in Rocq) |
| common/Memory.v | Mem.valid_pointer | lean-name CompCert.Mem.valid_pointer | BODY: `permb m b ofs Cur Nonempty` for `perm_dec m b ofs Cur Nonempty` |
| common/Memory.v | Mem.free | lean-name CompCert.Mem.free | BODY: `if rangePerm m b lo hi Cur Freeable then ...` for `if range_perm_dec ...` |
| common/Memory.v | Mem.load | lean-name CompCert.Mem.load | BODY: `if validAccess m chunk b ofs Readable then ...` for `if valid_access_dec ...` |
| common/Memory.v | Mem.loadbytes | lean-name CompCert.Mem.loadbytes | BODY: `if rangePerm m b ofs (ofs + n) Cur Readable then ...` for `if range_perm_dec ...` |
| common/Memory.v | Mem.store | lean-name CompCert.Mem.store | BODY: `if validAccess m chunk b ofs Writable then ...` for `if valid_access_dec ...` |
| common/Memory.v | Mem.storebytes | lean-name CompCert.Mem.storebytes | BODY: `if rangePerm ...` for `if range_perm_dec ...` |
| common/Memory.v | Mem.drop_perm | lean-name CompCert.Mem.drop_perm | BODY: `if h : rangePerm m b lo hi Cur Freeable = true then ...` for `if range_perm_dec ...` (dependent: the `nextblock_noaccess` obligation uses the guard) |

### common/Smallstep.v, common/Determinism.v

The constructors of Rocq's `CoInductive` predicates are constructor-like lemmas at the file level
(greatest fixed points, ADAPTATIONS.md, "Coinduction").

| rocq file | declaration | action | reason |
|---|---|---|---|
| common/Smallstep.v | forever.forever_intro | lean-name CompCert.Smallstep.forever_intro | coinductive predicate as a greatest fixed point; constructor-like lemma |
| common/Smallstep.v | forever_N.forever_N_star | lean-name CompCert.Smallstep.forever_N_star | idem |
| common/Smallstep.v | forever_N.forever_N_plus | lean-name CompCert.Smallstep.forever_N_plus | idem |
| common/Smallstep.v | forever_plus.forever_plus_intro | lean-name CompCert.Smallstep.forever_plus_intro | idem |
| common/Smallstep.v | forever_silent.forever_silent_intro | lean-name CompCert.Smallstep.forever_silent_intro | idem |
| common/Smallstep.v | forever_silent_N.forever_silent_N_star | lean-name CompCert.Smallstep.forever_silent_N_star | idem |
| common/Smallstep.v | forever_silent_N.forever_silent_N_plus | lean-name CompCert.Smallstep.forever_silent_N_plus | idem |
| common/Smallstep.v | forever_reactive.forever_reactive_intro | lean-name CompCert.Smallstep.forever_reactive_intro | idem |
| common/Determinism.v | possible_traceinf.possible_traceinf_cons | lean-name CompCert.Determinism.possible_traceinf_cons | coinductive predicate as a greatest fixed point; constructor-like lemma |
| common/Determinism.v | possible_traceinf'.possible_traceinf'_app | lean-name CompCert.Determinism.possible_traceinf'_app | idem |

### common/Events.v

The constructors of Rocq's `CoInductive` types and predicates are functions or constructor-like lemmas;
the `Parameter`s are fields of the Lean-only structure `CompCert.ExtSpec`; the `Axiom`s are section
hypotheses of section `EXTERNAL_CALL` with the Rocq names and statements (a section `variable` is not a
declaration, so the metric does not see it).

| rocq file | declaration | action | reason |
|---|---|---|---|
| common/Events.v | traceinf.Econsinf | lean-name CompCert.Events.Econsinf | `traceinf` is `Nat → event` (B1); the constructor is a function |
| common/Events.v | traceinf_sim.traceinf_sim_cons | lean-name CompCert.Events.traceinf_sim_cons | bisimilarity is pointwise equality (B1); constructor-like lemma |
| common/Events.v | traceinf_sim'.traceinf_sim'_cons | lean-name CompCert.Events.traceinf_sim'_cons | greatest fixed point (B1); constructor-like lemma |
| common/Events.v | traceinf'.Econsinf' | lean-name CompCert.Events.Econsinf' | `traceinf'` is `Nat → {t // t ≠ E0}` (B1); the constructor is a function |
| common/Events.v | external_functions_sem | lean-name CompCert.ExtSpec.external_functions_sem | Rocq `Parameter`: field of the Lean-only structure `ExtSpec` (CONVENTIONS §4) |
| common/Events.v | inline_assembly_sem | lean-name CompCert.ExtSpec.inline_assembly_sem | idem |
| common/Events.v | external_functions_properties | omitted | Rocq `Axiom`: the section hypothesis `external_functions_properties` of section `EXTERNAL_CALL` (CONVENTIONS §4), same name and statement |
| common/Events.v | inline_assembly_properties | omitted | idem (section hypothesis `inline_assembly_properties`) |
| common/Events.v | extcall_memcpy_sem | body | BODY: Rocq's divisibility premises (`Z.divide`: `al` divides `sz`, and, if `sz > 0`, `Ptrofs.unsigned osrc` and `Ptrofs.unsigned odst`) are written with the Boolean `zdivides al _ = true` (text of the previous port, kept: trusted definition); the same propositions by `Coqlib.zdivides_iff_dvd` (`-- Lean:` line) |

### common/Values.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| common/Values.v | Val.weak_valid_ptr, Val.weak_valid_ptr1, Val.weak_valid_ptr2 | omitted | `Let`s of sections `COMPARISONS` and `VAL_INJ_OPS`: local macros (CONVENTIONS P9), not declarations |

## cfrontend/

| rocq file | declaration | action | reason |
|---|---|---|---|
| cfrontend/Cshmgen.v | make_funcall | body | BODY: one extra executable test `id == 0` (no normalization `Sset` for the temporary `0`, which Rocq's `positive` identifiers cannot denote; the simulation's `match_cont` for the normalizing call needs `1 ≤ id`, ADAPTATIONS D2). Only a call whose result temporary is `0` differs; SimplExpr/SimplLocals produce none |
| cfrontend/Initializersproof.v | exec_init_ind3, exec_init_array_ind3, exec_init_struct_ind3, exec_init_scheme | omitted | `Scheme ... Minimality` and `Combined Scheme` of the mutual `exec_init`/`exec_init_array`/`exec_init_struct`: Lean generates the mutual recursors; `transl_init_rec_sound` (Rocq's statement) is proved with `exec_init.rec`, `exec_init_array.rec`, `exec_init_struct.rec` |

### cfrontend/SimplExpr.v, SimplExprspec.v, SimplExprproof.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| cfrontend/SimplExpr.v | first_unused_ident | omitted | Rocq's extraction `Parameter first_unused_ident : unit -> ident` is the file variable `variable (first_unused_ident : Unit → AST.ident)` (CONVENTIONS §4), taken by `initial_generator`, `transl_function`, `transl_fundef`, `transl_program`, and the field `first_unused_ident` of `Compiler.Oracles`; the certificate passes the value read from the Csyntax header |
| cfrontend/SimplExprspec.v | tr_expr_exprlist, expr_exprlist_ind | omitted | `Combined Scheme`s: the conjunctions of the mutual induction principles; the Lean proofs use the mutual recursors `tr_expr.rec` (`tr_expr_ind2`) and `Csyntax.expr.rec` (`expr_ind2`) with both motives |
| cfrontend/SimplExprproof.v | ge, tge, ce | omitted | section `Let`s, written out in the statements (`Csem.globalenv prog`, `Clight.globalenv tprog`, `cunit.prog_comp_env`): a `local notation` would capture the binder names `ge`/`tge` of the generic helpers (ADAPTATIONS SX4) |
| cfrontend/SimplExprproof.v | leftcontext_leftcontextlist_ind | omitted | `Combined Scheme` of `leftcontext_ind2`/`leftcontextlist_ind2` (both present, abbreviations of the recursors of `Cstrategy.leftcontext`) |

### cfrontend/ClightBigstep.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| cfrontend/ClightBigstep.v | exec_stmt_ind2, eval_funcall_ind2 | omitted | `Scheme ... with ... Minimality`: Lean generates the mutual recursors `exec_stmt.rec`/`eval_funcall.rec`; the proofs use mutual structural recursion (`exec_stmt_eval_funcall_steps`) |
| cfrontend/ClightBigstep.v | exec_stmt_funcall_ind | omitted | `Combined Scheme` of the above; `exec_stmt_eval_funcall_steps` is proved by mutual structural recursion on the derivations |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Scall | lean-name CompCert.ClightBigstep.execinf_Scall | mutual coinductive predicates as one greatest fixed point; constructor-like lemma |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sseq_1 | lean-name CompCert.ClightBigstep.execinf_Sseq_1 | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sseq_2 | lean-name CompCert.ClightBigstep.execinf_Sseq_2 | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sifthenelse | lean-name CompCert.ClightBigstep.execinf_Sifthenelse | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sloop_body1 | lean-name CompCert.ClightBigstep.execinf_Sloop_body1 | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sloop_body2 | lean-name CompCert.ClightBigstep.execinf_Sloop_body2 | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sloop_loop | lean-name CompCert.ClightBigstep.execinf_Sloop_loop | same |
| cfrontend/ClightBigstep.v | execinf_stmt.execinf_Sswitch | lean-name CompCert.ClightBigstep.execinf_Sswitch | same |
| cfrontend/ClightBigstep.v | evalinf_funcall.evalinf_funcall_internal | lean-name CompCert.ClightBigstep.evalinf_funcall_internal | same |

## backend/

### backend/Tailcall.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Tailcall.v | is_return, transf_instr | body | BODY: one extra executable test each, `0 < dst` on a move of the return chain (`is_return`) and `0 < res` (`transf_instr`): registers are `positive = Nat` and register 0 does not exist in Rocq; the proof's `is_return_spec`/`transf_instr_spec` and match relations use the positivity of the result register (ADAPTATIONS D7, D8). Only a call whose result or return-chain register is 0 stays a call; RTL generation produces none |

### backend/Cminor.v, backend/CminorSel.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Cminor.v | eval_funcall_ind2, exec_stmt_ind2 | omitted | `Scheme ... with ... Minimality`: Lean generates the mutual recursors `eval_funcall.rec`/`exec_stmt.rec`; the proofs use mutual structural recursion (`eval_funcall_exec_stmt_steps`) |
| backend/Cminor.v | eval_funcall_exec_stmt_ind2 | omitted | `Combined Scheme` of the above; `eval_funcall_exec_stmt_steps` is proved by mutual structural recursion on the derivations |
| backend/Cminor.v | evalinf_funcall.evalinf_funcall_internal | lean-name CompCert.Cminor.evalinf_funcall_internal | mutual coinductive predicates as one greatest fixed point; constructor-like lemma |
| backend/Cminor.v | execinf_stmt.execinf_Scall | lean-name CompCert.Cminor.execinf_Scall | same |
| backend/Cminor.v | execinf_stmt.execinf_Sifthenelse | lean-name CompCert.Cminor.execinf_Sifthenelse | same |
| backend/Cminor.v | execinf_stmt.execinf_Sseq_1 | lean-name CompCert.Cminor.execinf_Sseq_1 | same |
| backend/Cminor.v | execinf_stmt.execinf_Sseq_2 | lean-name CompCert.Cminor.execinf_Sseq_2 | same |
| backend/Cminor.v | execinf_stmt.execinf_Sloop_body | lean-name CompCert.Cminor.execinf_Sloop_body | same |
| backend/Cminor.v | execinf_stmt.execinf_Sloop_loop | lean-name CompCert.Cminor.execinf_Sloop_loop | same |
| backend/Cminor.v | execinf_stmt.execinf_Sblock | lean-name CompCert.Cminor.execinf_Sblock | same |
| backend/Cminor.v | execinf_stmt.execinf_Stailcall | lean-name CompCert.Cminor.execinf_Stailcall | same |
| backend/CminorSel.v | eval_expr_ind3, eval_exprlist_ind3, eval_condexpr_ind3 | omitted | `Scheme ... with ... Minimality` of the mutual `eval_expr`/`eval_exprlist`/`eval_condexpr`: Lean generates the mutual recursors; `eval_lift_expr` is proved by mutual structural recursion |

### backend/Selection.v, backend/RTLgen.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Selection.v | compile_switch | body | BODY: Rocq's `Parameter compile_switch` is extracted to OCaml (`backend/Switchaux.ml`); the Lean definition is that algorithm (`Switch.compileSwitch`, lean/exec/SwitchCompile), so that the generated CminorSel is CompCert's. The parameter itself is an explicit argument of `sel_stmt`, `sel_function`, `sel_fundef`, `sel_program` and the field `compile_switch` of `Compiler.Oracles`, so the correctness proofs hold for every value (`sel_stmt` checks the tree with `validate_switch`, as in Rocq); the certificate of `lean/exec/X86Certificate` passes this definition |
| backend/Selection.v | sel_switch_int | body | BODY: Rocq's `Int.repr n` and `(fun arg => arg)` are written `Wrd.repr 32 n` (the function `Int.repr`) and `id`, and the third function's binder is `n` (Rocq: `ofs`); same function |
| backend/Selection.v | sel_switch_long | body | BODY: Rocq's `Int64.repr n` is written `Wrd.repr 64 n` (the function `Int64.repr`); same function |
| backend/Selection.v | if_conversion_heuristic | body | BODY: Rocq's `Parameter if_conversion_heuristic` is extracted to OCaml (`backend/Selectionaux.ml`); the Lean definition is its default x86 policy (private helpers; flags `-fif-conversion`, `-ffavor-branchless` read through the Lean-only `Compopts.optimIfConversion`, `Compopts.optimBranchless`), so that the generated CminorSel is CompCert's. The parameter itself is an explicit argument of `if_conversion_base`, `if_conversion`, `sel_stmt`, `sel_function`, `sel_fundef`, `sel_program` and the field `if_conversion_heuristic` of `Compiler.Oracles`, so the correctness proofs hold for every value; the certificate of `lean/exec/X86Certificate` passes this definition |
| backend/Selection.v | sel_program | body | BODY: passes the program-specific relocatability predicate `programSymbolIsRelocatable p` (Lean-only; Rocq: the extraction parameter `symbol_is_relocatable`, `C2C.atom_needs_GOT_access` on Linux) to `sel_fundef` |
| backend/RTLgen.v | more_likely | body | BODY: Rocq's `Parameter more_likely` is extracted to OCaml (`backend/RTLgenaux.ml`); the Lean definition is that heuristic (sizes of the two branches, `size_stmt` depth 4 capped at 100; private helpers named after RTLgenaux.ml), so that the generated RTL is CompCert's. The parameter itself is an explicit argument of `transl_stmt` … `transl_program` and the field `more_likely` of `Compiler.Oracles`, so the correctness proofs hold for every value; the certificate of `lean/exec/X86Certificate` passes this definition |

### backend/Inlining.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Inlining.v | inlining_info | body | BODY: Rocq's `Parameter inlining_info: Type` (implemented in OCaml, `Inliningaux.ml`) is the set of eligible identifiers `PTree.t Unit`, computed by the port's external candidate exporter (ADAPTATIONS.md, extraction parameters) |
| backend/Inlining.v | inlining_analysis | omitted | Rocq's `Parameter inlining_analysis: program -> inlining_info` (OCaml) is an explicit argument of `funenv_program` and `transf_program` (CONVENTIONS §4) and the field `inlining_analysis` of `Compiler.Oracles`; the certificate passes the constant function returning the exporter's candidate set |
| backend/Inlining.v | should_inline | body | BODY: Rocq's `Parameter should_inline` (OCaml) is membership in the candidate set, `(PTree.get id io).isSome`: the exporter applies CompCert's heuristic when it builds the set |
| backend/Inlining.v | shiftpos | body | BODY: Rocq's `Pos.pred (Pos.add p amount)` with the guard `if p = 0 then 0` (P3: `positive = Nat`, `0` is not a Rocq `positive` and `PTree` ignores it; the inlining proofs use `shiftpos 0 _ = 0`); equal to Rocq's value on every positive `p` |

### backend/NeedDomain.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/NeedDomain.v | NE.get, NE.set | body | BODY: Rocq's `NE := LPMap1(NVal)` gives `LPMap1.get r`/`LPMap1.set r`; the Lean bodies use the key `r + 1` (register `0` is an ordinary register in the port's RTL, `LPMap1` treats the key `0` as absent; ADAPTATIONS AN-N1) |

### backend/Cminortyping.v, backend/RTLtyping.v

Rocq's `Module S := UniSolver(RTLtypes)` is the port's own unification solver, in the namespace `S` of
`backend/Cminortyping.lean` with UniSolver's names (re-exported as the namespace `S` of
`backend/RTLtyping.lean`); `RTLtypes.instTYPE_ALGEBRA` packages `RTLtypes` as a `TYPE_ALGEBRA`
(CONVENTIONS §5). The completeness lemmas of RTLtyping carry P3 positivity premises on the registers the
solver records.

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Cminortyping.v | S.typenv, S.initial, S.set, S.set_list, S.move, S.satisf, S.solve | body | BODY: stand-ins for `UniSolver(RTLtypes)` (common/Unityping.v): the port's solver records every constraint `T(x) = ty` (`set`, failing on the absent key `0`) and every equation `T(x) = T(y)` (`move`, which never reports a change), then `solve` propagates the known types along the equations `2 * n + 1` times and checks the candidate assignment against all recorded constraints; `satisf` is over the recorded lists. Rocq's `set`/`move` refine `te_typ` eagerly and `solve` iterates `solve_rec` to a fixpoint. Kept because UniSolver's `set`/`move` store nothing at the absent key `0` (`positive` is `Nat`, P3), so its soundness lemmas over the merged common/Unityping.lean need `0 < x` (`UniSolver.set_sound`, `set_list_sound`, `move_sound`, `solve_sound`); over it, `type_function_sound` (Cminortyping) and `type_function_correct` (RTLtyping) would be false for a function using the identifier/register `0` and would need a premise "every identifier/register of `f` is positive" that Selectionproof (via `wt_program`) and the compiler theorem cannot discharge; and backend/Allocproof.lean derives the positivity of defined registers and parameters from the rejection of `0` (lean/support/RTLtypingPositiveProof.lean: `typeFunctionDefPositive`, `typeFunctionParamPositive`). The switch to `UniSolver` needs either a `0`-rejecting `UniSolver` (common/Unityping.v body) or such premises. |
| backend/Cminortyping.v | def_env | body | BODY: Rocq's body with the positivity premise `0 < id` (P3): nothing is stored at the absent key `0`, so without it `wt_state` could not be preserved by entering a function whose `fn_vars` list `0` |
| backend/RTLtyping.v | type_ros | body | BODY: Rocq's body over the port's solver `Cminortyping.S` (re-exported as `S`) instead of `UniSolver(RTLtypes)`, for the positivity reason of the `backend/Cminortyping.v` `S.*` row (over `UniSolver`, `type_function_correct` would need a positivity premise on the registers of `f`, and Allocproof's register positivity comes from the solver's rejection of `0`) |
| backend/RTLtyping.v | type_builtin_arg | body | BODY: Rocq's body over the port's solver `Cminortyping.S` (re-exported as `S`) instead of `UniSolver(RTLtypes)` (same reason as `type_ros`) |
| backend/RTLtyping.v | type_builtin_res | body | BODY: Rocq's body over the port's solver `Cminortyping.S` (re-exported as `S`) instead of `UniSolver(RTLtypes)` (same reason as `type_ros`) |
| backend/RTLtyping.v | type_instr | body | BODY: Rocq's body over the port's solver `Cminortyping.S` (re-exported as `S`) instead of `UniSolver(RTLtypes)` (same reason as `type_ros`); `xtype_eq` is AST's `xtype_eq` |
| backend/RTLtyping.v | type_function | body | BODY: Rocq's body over the port's solver `Cminortyping.S` (`S.initial`, `S.set_list`, `S.solve`) instead of `UniSolver(RTLtypes)` (same reason as `type_ros`); `S.solve`'s completeness on the reachable solver states is proved privately for `type_function_complete` |

### backend/Allocation.v, backend/Linearize.v

| rocq file | declaration | action | reason |
|---|---|---|---|
| backend/Allocation.v | regalloc | omitted | extraction `Parameter` (the OCaml register allocator): the section variable `regalloc` of `transf_function`, `transf_fundef`, `transf_program` (CONVENTIONS §4), the field `regalloc` of `Compiler.Oracles`; the certificate supplies CompCert's allocation, validated by `transf_function` |
| backend/Linearize.v | enumerate_aux | omitted | extraction `Parameter` (the OCaml `Linearizeaux.enumerate_aux`): the section variable `enumerate_aux` of `enumerate`, `transf_function`, `transf_fundef`, `transf_program` (CONVENTIONS §4, as Allocation's `regalloc`) and the field `enumerate_aux` of `Compiler.Oracles`; the certificate passes the Lean-only port of the heuristic, `Linearize.enumerateHeuristic` (ADAPTATIONS.md §5) |

## x86/

| rocq file | declaration | action | reason |
|---|---|---|---|
| x86/Conventions1.v | loc_result | lean-name CompCert.Conventions1.loc_result | BODY: eta-expanded (`fun s => if Archi.ptr64 then loc_result_64 s else loc_result_32 s`), the form the downstream proofs unfold; same function |
| x86/SelectOp.vp | symbol_is_relocatable | body | BODY: Rocq's extraction `Parameter` (OCaml `C2C.atom_needs_GOT_access`) is an explicit argument of `addrsymbol` and of the Selection functions (CONVENTIONS §4); `Selection.sel_program` passes the program-specific `Selection.programSymbolIsRelocatable p`. The declaration stays as the constant `fun _ => false`, which Constprop passes to `ConstpropOp.const_for_result` (whose correctness holds for every predicate) |
| x86/Asmgen.v | extcond.Cond_base | lean-name CompCert.Asmgen.extcond.base | constructor names of the previous port (`base`, `or`, `and`), written `.base c` in Asmgen, Asmgenproof1 and Asmgenproof terms; a rename is a code change (not done) |
| x86/Asmgen.v | extcond.Cond_or | lean-name CompCert.Asmgen.extcond.or | as `extcond.Cond_base` |
| x86/Asmgen.v | extcond.Cond_and | lean-name CompCert.Asmgen.extcond.and | as `extcond.Cond_base` |

## x86_64/

| rocq file | declaration | action | reason |
|---|---|---|---|
| x86_64/Archi.v | win64 | body | BODY: Rocq's extraction `Parameter win64: bool` (set by the configuration) is `def win64 := false`: the port is configured for the System V ABI only; making it an argument (CONVENTIONS §4) would thread it through Conventions1, Stacklayout and their proofs up to `compileCorrect` |

## driver/

`driver/Compiler.v`: separate compilation is Rocq's (`CompCert's_passes` is Rocq's `mkpass` list over
the `TransfLink` instances of the pass proofs; `match_prog`, `separate_transf_c_program_correct` and the
section SEPARATE_COMPILATION of Complements have Rocq's statements).

| rocq file | declaration | action | reason |
|---|---|---|---|
| driver/Compopts.v | optim_tailcalls, optim_constprop, optim_CSE, optim_redundancy, debug | body | BODY: Rocq's extraction `Parameter`s (OCaml accessors of `Clflags.ml`) are definitions returning the flags' values under CompCert 3.17 `-O` (`true`, `true`, `true`, `true`, `false`), the options of the differential oracle (ADAPTATIONS DR1); the pipeline does not read them: it reads the fields of `Compiler.Oracles` with the same names (theorems for every value), and the certificate passes these definitions; `debug` is also read directly by SimplLocals (`Sset_debug`, `add_debug_vars`, `add_debug_params`), whose proof uses the value `false` |
| driver/Compopts.v | optim_for_size, propagate_float_constants, generate_float_constants, va_strict, thumb | body | BODY: Rocq's extraction `Parameter`s (OCaml accessors of `Clflags.ml`) are definitions returning the flags' values under CompCert 3.17 `-O` (`false`, `true`, `true`, `false`, `false`; ADAPTATIONS DR1), read inside the passes (SelectDiv; ValueAnalysis; Constprop; ValueDomain and ValueAnalysis; no x86 reader), not by the pipeline: they are not `Oracles` fields, and the theorems hold at these values (SelectDivproof and Constpropproof unfold them) |
| driver/Compiler.v | CompCert's_passes | body | BODY: Rocq's list of 21 `mkpass` entries in Rocq's order, over the Rocq-named `match_prog` of every pass, with two differences: the CSE entry is `match_if O.optim_CSE match_prog_CSE`, where the Lean-only `match_prog_CSE p tp` is `CSEproof.match_prog p tp ∧ CSE.ProgramPositive p` (the positivity of the CSE input, P3 premise of `CSEproof.transf_program_correct`; its `TransfLink` instance `TransfCSEPositiveLink` proves that linking preserves it, `link_ProgramPositive`); and the extraction parameters are the fields of the oracles `O` (`O.optim_*`, `O.debug`, `O.compile_switch`, `O.if_conversion_heuristic`, `O.more_likely`, `O.inlining_analysis`, `O.regalloc`, `O.enumerate_aux`; CONVENTIONS §4), where Rocq names the `Parameter`s directly |
