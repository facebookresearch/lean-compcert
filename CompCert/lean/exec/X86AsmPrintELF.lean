import CompCert.lean.exec.Load
import CompCert.x86.Asmgen

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: a port of
CompCert's untrusted OCaml Asm expansion and printing (`x86/Asmexpand.ml`, `backend/PrintAsm.ml`,
`x86/TargetPrinter.ml`; OCaml, not Rocq files), used by `x86c`'s optional Lean printer. Outside the
theorem. -/

/-!
# GNU assembly printer for x86-64 ELF, following CompCert 3.17

Untrusted: the theorem `X86Certificate.compileCorrect` stops at the Asm AST.
This printer follows the three OCaml files that turn CompCert's Asm into a
`.s` file, so that the two compilers can be compared on their assembly text
(`tools/e2e.sh`, `docs/E2E.md`):

- `x86/Asmexpand.ml`: `expand` rewrites the pseudo-instructions
  (`Pallocframe`, `Pfreeframe`, the inlined builtins, the `%al` fix-up of
  variadic calls) into real instructions;
- `x86/TargetPrinter.ml` (`ELF_System`) and `backend/PrintAsm.ml`: `program`
  prints the expanded code, literal pools, jump tables and data.

What CompCert takes from the C front end's atom table (`C2C.decl_atom`) comes
from the atom table printed by the exporter (`cpass2sexp-x86 -atoms`, x86c's
optional fifth argument): static or not, ISO C99 inline definition,
alignment, sections.  Names come from the name table of the Csyntax export.
Without the atom table, `AtomInfo.ofProgram` reconstructs this information
from the loaded program; ISO C99 inline definitions (printed) and user
sections (default sections) are then approximated, because the Csyntax AST
does not record them.

One builtin has no CompCert counterpart: the port compiles `printf` as
`Pbuiltin (EF_external "printf" sg)` (front end in interpreter mode, see
`docs/E2E.md` §3).  It is printed as a real System V call that preserves
every register the Asm semantics of `Pbuiltin` preserves.

Otherwise fail-closed: inline assembly, aiT annotations, debug sections and
malformed builtins are errors.
-/

namespace CompCert.X86AsmPrintELF


abbrev M := Except String

/-! ## Atom information (CompCert's `C2C.decl_atom`) -/

/-- `Sections.initialized`. -/
inductive Initialized where
  | uninit | init | reloc
  deriving BEq, Inhabited, Repr

/-- `Sections.section_name`, without the debug sections. -/
inductive SectionName where
  | text
  | data (i : Initialized)
  | smallData (i : Initialized)
  | const (i : Initialized)
  | smallConst (i : Initialized)
  | string (size : Nat)
  | literal (size : Nat)
  | jumptable
  | user (name : String) (writable executable : Bool)
  deriving BEq, Inhabited, Repr

/-- One entry of the atom table printed by `cpass2sexp-x86 -atoms`. -/
structure AtomEntry where
  id : AST.ident
  name : String
  isStatic : Bool
  isoInline : Bool
  alignment : Option Nat
  sections : List SectionName
  deriving Inhabited

private def decInitialized : Sexp → M Initialized
  | .atom "uninit" => pure .uninit
  | .atom "init" => pure .init
  | .atom "reloc" => pure .reloc
  | _ => throw "atom table: bad initialization kind"

private def decBool : Sexp → M Bool
  | .atom "t" => pure true
  | .atom "f" => pure false
  | _ => throw "atom table: bad boolean"

private def decSection : Sexp → M SectionName
  | .atom "text" => pure .text
  | .atom "jumptable" => pure .jumptable
  | .node l => do
      match ← Sexp.expectAtom (← Sexp.nth l 0) with
      | "data" => return .data (← decInitialized (← Sexp.nth l 1))
      | "small-data" => return .smallData (← decInitialized (← Sexp.nth l 1))
      | "const" => return .const (← decInitialized (← Sexp.nth l 1))
      | "small-const" => return .smallConst (← decInitialized (← Sexp.nth l 1))
      | "string" => return .string (← Sexp.toNat (← Sexp.nth l 1))
      | "literal" => return .literal (← Sexp.toNat (← Sexp.nth l 1))
      | "user" =>
          let name ← Sexp.expectStr (← Sexp.nth l 1)
          let w ← decBool (← Sexp.nth l 2)
          let x ← decBool (← Sexp.nth l 3)
          return .user name w x
      | _ => throw "atom table: unknown section"
  | _ => throw "atom table: unsupported section (debug or aiT sections)"

private def decAtom (e : Sexp) : M AtomEntry := do
  let l ← Sexp.expectNode e
  let alignment ← match ← Sexp.nth l 4 with
    | .atom "none" => pure none
    | a => some <$> Sexp.toNat a
  return { id := ← Sexp.toNat (← Sexp.nth l 0), name := ← Sexp.expectStr (← Sexp.nth l 1),
           isStatic := ← decBool (← Sexp.nth l 2), isoInline := ← decBool (← Sexp.nth l 3),
           alignment, sections := ← (← Sexp.expectNode (← Sexp.nth l 5)).toList.mapM decSection }

/-- Parse the output of `cpass2sexp-x86 -atoms`: `(atoms (ENTRY ...))`. -/
def parseAtoms (text : String) : M (List AtomEntry) := do
  let e ← Sexp.parse text
  let l ← Sexp.tagged "atoms" e
  (← Sexp.expectNode (← Sexp.nth l 0)).toList.mapM decAtom

structure AtomInfo where
  name : AST.ident → String
  isStatic : AST.ident → Bool
  /-- `C2C.atom_needs_GOT_access` in PIE mode, which is also the port's
  `Selection.programSymbolIsRelocatable`: external functions, extern and
  tentative public variables, undeclared identifiers. -/
  relocatable : AST.ident → Bool
  /-- `C2C.atom_alignof` (the printer defaults to 8). -/
  alignment : AST.ident → Option Nat
  /-- `C2C.atom_sections`. -/
  sections : AST.ident → List SectionName
  /-- `C2C.atom_is_iso_inline_definition`: no code is printed. -/
  isoInline : AST.ident → Bool

private def lookup {A : Type} (table : List (AST.ident × A)) (id : AST.ident) : Option A :=
  (table.find? (·.1 == id)).map (·.2)

/-- `PrintCsyntax.re_string_literal`, which `PrintAsm.print_init_data` also
uses to decide on `.ascii`. -/
def isStringLiteralName (name : String) : Bool :=
  match name.splitOn "__stringlit_" with
  | ["", digits] => !digits.isEmpty && digits.all Char.isDigit
  | _ => false

private def isTentative : List AST.init_data → Bool
  | [] => true
  | [.Init_space _] => true
  | _ => false

private def charWidth (env : Ctypes.composite_env) : Ctypes.type → Option Nat
  | .Tarray elem _ _ => some (Ctypes.sizeof env elem).toNat
  | _ => none

private def isZeroElement : AST.init_data → Bool
  | .Init_int8 n | .Init_int16 n | .Init_int32 n => Wrd.unsigned n == 0
  | .Init_int64 n => Wrd.unsigned n == 0
  | _ => false

/-- The sections C2C would have chosen, reconstructed from the AST when no
atom table is given: `Sections.for_stringlit` for string literals (mergeable
only without an inner zero element, of any width: the linker splits
mergeable string sections at zero elements), `Sections.for_variable`
otherwise ("uninitialised" is recognised as a single `Init_space`). -/
private def fallbackVarSection (stringWidth : Option Nat) (v : AST.globvar Unit) : SectionName :=
  match stringWidth with
  | some width =>
      if v.gvar_init.dropLast.any isZeroElement then .string 0 else .string width
  | none =>
      let readonly := v.gvar_readonly && !v.gvar_volatile
      let kind : Initialized :=
        match v.gvar_init with
        | [.Init_space _] => .uninit
        | init => if init.any (fun | .Init_addrof .. => true | _ => false) then .reloc else .init
      if readonly then .const kind else .data kind

private def addrRefs (a : Asm.addrmode) : List AST.ident :=
  match a.const with
  | .inr (id, _) => [id]
  | .inl _ => []

private def builtinArgRefs : AST.builtin_arg Asm.preg → List AST.ident
  | .BA_loadglobal _ id _ | .BA_addrglobal id _ => [id]
  | .BA_splitlong hi lo | .BA_addptr hi lo => builtinArgRefs hi ++ builtinArgRefs lo
  | _ => []

/-- The global identifiers an instruction refers to (calls, tail calls,
symbol addresses, RIP-relative operands, builtin arguments). -/
private def instructionRefs : Asm.instruction → List AST.ident
  | .Pcall_s id _ | .Pjmp_s id _ | .Pmov_rs _ id => [id]
  | .Pmovl_rm _ a | .Pmovq_rm _ a | .Pmovl_mr a _ | .Pmovq_mr a _
  | .Pmovsd_fm _ a | .Pmovsd_mf a _ | .Pmovss_fm _ a | .Pmovss_mf a _
  | .Pfldl_m a | .Pfstpl_m a | .Pflds_m a | .Pfstps_m a
  | .Pmovb_mr a _ | .Pmovw_mr a _ | .Pmovzb_rm _ a | .Pmovsb_rm _ a
  | .Pmovzw_rm _ a | .Pmovsw_rm _ a | .Pleal _ a | .Pleaq _ a
  | .Pmov_rm_a _ a | .Pmov_mr_a a _ | .Pmovsd_fm_a _ a | .Pmovsd_mf_a a _
  | .Paddl_mi a _ | .Pmovb_rm _ a | .Pmovsq_mr a _ | .Pmovsq_rm _ a
  | .Pmovw_rm _ a => addrRefs a
  | .Pbuiltin _ args _ => args.flatMap builtinArgRefs
  | _ => []

/-- Every global identifier referred to by the code and the data of `p`
that are printed (functions for which `skip` holds are not). -/
private def programRefs (p : Asm.program) (skip : AST.ident → Bool) : List AST.ident :=
  p.prog_defs.flatMap fun
    | (id, .Gfun (.Internal f)) => if skip id then [] else f.fn_code.flatMap instructionRefs
    | (_, .Gvar v) => v.gvar_init.filterMap fun | .Init_addrof id _ => some id | _ => none
    | _ => []

/-- A given atom table must describe this program, as produced by the same
front-end invocation (same flags) as the Csyntax and the certificates:
same names, an entry for every definition, `static` consistent with
`prog_public`, and no ISO inline definition (which is not printed) that the
code or data still refers to. -/
private def checkAtomTable (nameOf : AST.ident → String) (p : Asm.program)
    (table : List (AST.ident × AtomEntry)) : M Unit := do
  for (id, a) in table do
    if nameOf id != a.name then
      throw s!"atom table does not match the program: {id} is {a.name}, not {nameOf id}"
  let isoInline := fun id => match table.find? (·.1 == id) with
    | some (_, a) => a.isoInline
    | none => false
  let refs := programRefs p isoInline
  for (id, def_) in p.prog_defs do
    let defined := match def_ with
      | .Gfun (.Internal _) => true
      | .Gvar v => !v.gvar_init.isEmpty
      | _ => false
    match table.find? (·.1 == id) with
    | none =>
        if defined then throw s!"atom table has no entry for the definition of {nameOf id}"
    | some (_, a) =>
        if defined && a.isStatic == p.prog_public.contains id then
          throw s!"atom table: static flag of {nameOf id} disagrees with prog_public"
        if a.isoInline then
          match def_ with
          | .Gfun (.Internal _) =>
              if refs.contains id then
                throw s!"atom table: {nameOf id} is an ISO inline definition (not printed) but is still referred to"
          | _ => pure ()

private def fromAtomTable {A : Type} (table : List (AST.ident × AtomEntry))
    (field : AtomEntry → A) (fallback : AST.ident → A) (id : AST.ident) : A :=
  match lookup table id with
  | some a => field a
  | none => fallback id

/-- Build the atom information.  With the atom table of the front end
(`atoms`), static, ISO inline, alignment and sections are C2C's own; without
it they are reconstructed from the loaded program, and ISO C99 inline
definitions and user sections (`__attribute__((section))`, `#pragma
section`), which the Csyntax AST does not record, are approximated (inline
definitions printed, default sections). -/
def AtomInfo.ofProgram (source : Load.LoadedProgram) (p : Asm.program)
    (atoms : Option (List AtomEntry)) : M AtomInfo := do
  let names := source.names
  let env := source.prog.prog_comp_env
  let ctypes : List (AST.ident × Ctypes.type) := source.prog.prog_defs.filterMap fun
    | (id, .Gvar v) => some (id, v.gvar_info)
    | _ => none
  let nameOf := fun id => (lookup names id).getD s!"__compcertlean_{id}"
  let table : List (AST.ident × AtomEntry) := (atoms.getD []).map fun a => (a.id, a)
  if atoms.isSome then checkAtomTable nameOf p table
  let stringWidth := fun id =>
    if isStringLiteralName (nameOf id) then
      some ((lookup ctypes id).bind (charWidth env) |>.getD 1)
    else none
  let fromTable := fun {A : Type} => fromAtomTable (A := A) table
  return {
    name := nameOf
    isStatic := fromTable (·.isStatic) fun id => !(p.prog_public.contains id)
    relocatable := fun id =>
      match lookup p.prog_defs id with
      | none => true
      | some (.Gfun (.External _)) => true
      | some (.Gfun (.Internal _)) => false
      | some (.Gvar v) => p.prog_public.contains id && isTentative v.gvar_init
    alignment := fromTable (·.alignment) fun id =>
      match stringWidth id with
      | some w => some w
      | none => (lookup ctypes id).map fun ty => (Ctypes.alignof env ty).toNat
    sections := fromTable (·.sections) fun id =>
      match lookup p.prog_defs id with
      | some (.Gvar v) => [fallbackVarSection (stringWidth id) v]
      | _ => [.text, .literal 0, .jumptable]
    isoInline := fromTable (·.isoInline) fun _ => false }

/-! ## Asmexpand -/

private structure ExpandState where
  code : Array Asm.instruction := #[]
  nextLabel : Csyntax.label
  stacksize : Int := 0

private abbrev E := StateT ExpandState M

private def emit (i : Asm.instruction) : E Unit :=
  modify fun s => { s with code := s.code.push i }

private def newLabel : E Csyntax.label := do
  let s ← get
  set { s with nextLabel := s.nextLabel + 1 }
  return s.nextLabel

/-- Asmexpand's `align n a` for a power of two `a`: rounds up for `n ≥ 0`,
and `n land (-a)` (towards minus infinity) otherwise. -/
private def align (n a : Int) : Int :=
  if n ≥ 0 then ((n + a - 1) / a) * a else Int.fdiv n a * a

private def isFloatType : AST.xtype → Bool
  | .Xfloat | .Xsingle => true
  | _ => false

/-- `next_arg_locations 0 0 0`: integer and float registers used, and the size
of the stack arguments. -/
private def nextArgLocations (args : List AST.xtype) : Nat × Nat × Int :=
  args.foldl (fun (ir, fr, ofs) ty =>
    if isFloatType ty then
      if fr < 8 then (ir, fr + 1, ofs) else (ir, fr, ofs + 8)
    else if ty == .Xvoid then (ir, fr, ofs)
    else if ir < 6 then (ir + 1, fr, ofs) else (ir, fr, ofs + 8)) (0, 0, 0)

private def isVariadic (sig : AST.signature) : Bool := sig.sig_cc.cc_vararg.isSome

/-- `sp_adjustment_elf64`: the frame adjustment and, for variadic functions,
the offset of the register save area. -/
private def spAdjustment (sig : AST.signature) (size : Int) : Int × Option Int :=
  if isVariadic sig then
    let ofs := align (size - 8) 16
    let size := align (ofs + 176 + 8) 16
    (size - 8, some ofs)
  else (align size 16 - 8, none)

private def linearAddr (reg : Asm.ireg) (ofs : Int) : Asm.addrmode := ⟨some reg, none, .inl ofs⟩

private def offsetAddressing (a : Asm.addrmode) (delta : Int) : Asm.addrmode :=
  { a with const := match a.const with
    | .inl n => .inl (n + delta)
    | .inr (id, n) => .inr (id, Ptrofs.add n (Ptrofs.repr delta)) }

private def emitLeaq (r : Asm.ireg) (a : Asm.addrmode) : E Unit := do
  match Asmgen.normalize_addrmode_64 a with
  | (a, none) => emit (.Pleaq r a)
  | (a, some delta) => emit (.Pleaq r a); emit (.Paddq_ri r delta)

private def addressingOfBuiltinArg : AST.builtin_arg Asm.preg → M Asm.addrmode
  | .BA (.IR r) => pure (linearAddr r 0)
  | .BA_addrstack ofs => pure (linearAddr .RSP (Ptrofs.unsigned ofs))
  | .BA_addrglobal id ofs => pure ⟨none, none, .inr (id, ofs)⟩
  | .BA_addptr (.BA (.IR r)) (.BA_int n) => pure (linearAddr r (Wrd.signed n))
  | .BA_addptr (.BA (.IR r)) (.BA_long n) => pure (linearAddr r (Wrd.signed n))
  | _ => throw "builtin argument outside the addressing modes of Asmexpand"

private def expandMemcpySmall (size : Int) (src dst : Asm.addrmode) : E Unit := do
  let mut src := src
  let mut dst := dst
  let mut size := size
  while size > 0 do
    if size ≥ 8 then
      emit (.Pmovq_rm .RCX src); emit (.Pmovq_mr dst .RCX)
      src := offsetAddressing src 8; dst := offsetAddressing dst 8; size := size - 8
    else if size ≥ 4 then
      emit (.Pmovl_rm .RCX src); emit (.Pmovl_mr dst .RCX)
      src := offsetAddressing src 4; dst := offsetAddressing dst 4; size := size - 4
    else if size ≥ 2 then
      emit (.Pmovw_rm .RCX src); emit (.Pmovw_mr dst .RCX)
      src := offsetAddressing src 2; dst := offsetAddressing dst 2; size := size - 2
    else
      emit (.Pmovb_rm .RCX src); emit (.Pmovb_mr dst .RCX)
      src := offsetAddressing src 1; dst := offsetAddressing dst 1; size := size - 1

private def isReg (arg : AST.builtin_arg Asm.preg) (r : Asm.ireg) : Bool :=
  match arg with
  | .BA (.IR r') => r' == r
  | _ => false

private def expandMemcpy (size : Int) (args : List (AST.builtin_arg Asm.preg)) : E Unit := do
  match args with
  | [dst, src] =>
      if size ≤ 32 then
        expandMemcpySmall size (← addressingOfBuiltinArg src) (← addressingOfBuiltinArg dst)
      else do
        if !isReg src .RSI then emitLeaq .RSI (← addressingOfBuiltinArg src)
        if !isReg dst .RDI then emitLeaq .RDI (← addressingOfBuiltinArg dst)
        emit (.Pmovl_ri .RCX (Wrd.repr 32 (size / 4)))
        emit .Prep_movsl
        if size % 4 ≥ 2 then emit .Pmovsw
        if size % 2 ≥ 1 then emit .Pmovsb
  | _ => throw "ill-formed memcpy builtin"

private def expandVload (chunk : AST.memory_chunk) (args : List (AST.builtin_arg Asm.preg))
    (res : AST.builtin_res Asm.preg) : E Unit := do
  let addr ← match args with
    | [a] => addressingOfBuiltinArg a
    | _ => throw "ill-formed volatile load"
  match chunk, res with
  | .Mbool, .BR (.IR r) | .Mint8unsigned, .BR (.IR r) => emit (.Pmovzb_rm r addr)
  | .Mint8signed, .BR (.IR r) => emit (.Pmovsb_rm r addr)
  | .Mint16unsigned, .BR (.IR r) => emit (.Pmovzw_rm r addr)
  | .Mint16signed, .BR (.IR r) => emit (.Pmovsw_rm r addr)
  | .Mint32, .BR (.IR r) => emit (.Pmovl_rm r addr)
  | .Mint64, .BR (.IR r) => emit (.Pmovq_rm r addr)
  | .Mfloat32, .BR (.FR r) => emit (.Pmovss_fm r addr)
  | .Mfloat64, .BR (.FR r) => emit (.Pmovsd_fm r addr)
  | _, _ => throw "volatile load outside Asmexpand's cases"

private def expandVstore (chunk : AST.memory_chunk) (args : List (AST.builtin_arg Asm.preg)) : E Unit := do
  match args with
  | [a, src] =>
      let addr ← addressingOfBuiltinArg a
      match chunk, src with
      | .Mbool, .BA (.IR r) | .Mint8signed, .BA (.IR r) | .Mint8unsigned, .BA (.IR r) =>
          emit (.Pmovb_mr addr r)
      | .Mint16signed, .BA (.IR r) | .Mint16unsigned, .BA (.IR r) => emit (.Pmovw_mr addr r)
      | .Mint32, .BA (.IR r) => emit (.Pmovl_mr addr r)
      | .Mint64, .BA (.IR r) => emit (.Pmovq_mr addr r)
      | .Mfloat32, .BA (.FR r) => emit (.Pmovss_mf addr r)
      | .Mfloat64, .BA (.FR r) => emit (.Pmovsd_mf addr r)
      | _, _ => throw "volatile store outside Asmexpand's cases"
  | _ => throw "ill-formed volatile store"

private def expandFma (args : List (AST.builtin_arg Asm.preg)) (res : AST.builtin_res Asm.preg)
    (i132 i213 i231 : Asm.freg → Asm.freg → Asm.freg → Asm.instruction) : E Unit := do
  match args, res with
  | [.BA (.FR a1), .BA (.FR a2), .BA (.FR a3)], .BR (.FR r) =>
      if r == a1 then emit (i132 a1 a3 a2)
      else if r == a2 then emit (i213 a2 a1 a3)
      else if r == a3 then emit (i231 a3 a1 a2)
      else do emit (.Pmovsd_ff r a3); emit (i231 r a1 a2)
  | _, _ => throw "ill-formed fma builtin"

private def expandVaStart (sig : AST.signature) (r : Asm.ireg) : E Unit := do
  unless isVariadic sig do throw "va_start used in non-vararg function"
  let (ir, fr, ofs) := nextArgLocations sig.sig_args
  let stacksize := (← get).stacksize
  emit (.Pmovl_ri .RAX (Wrd.repr 32 (ir * 8)))
  emit (.Pmovl_mr (linearAddr r 0) .RAX)
  emit (.Pmovl_ri .RAX (Wrd.repr 32 (6 * 8 + fr * 16)))
  emit (.Pmovl_mr (linearAddr r 4) .RAX)
  emitLeaq .RAX (linearAddr .RSP (stacksize + ofs))
  emit (.Pmovq_mr (linearAddr r 8) .RAX)
  emitLeaq .RAX (linearAddr .RSP (stacksize - 192))
  emit (.Pmovq_mr (linearAddr r 16) .RAX)

private def expandBuiltinInline (sig : AST.signature) (name : String)
    (args : List (AST.builtin_arg Asm.preg)) (res : AST.builtin_res Asm.preg) : E Unit := do
  let movIfNe := fun (r a : Asm.ireg) => if a != r then emit (.Pmov_rr r a) else pure ()
  match name, args, res with
  | "__builtin_bswap", [.BA (.IR a)], .BR (.IR r)
  | "__builtin_bswap32", [.BA (.IR a)], .BR (.IR r) => movIfNe r a; emit (.Pbswap32 r)
  | "__builtin_bswap64", [.BA (.IR a)], .BR (.IR r) => movIfNe r a; emit (.Pbswap64 r)
  | "__builtin_bswap16", [.BA (.IR a)], .BR (.IR r) => movIfNe r a; emit (.Pbswap16 r)
  | "__builtin_clz", [.BA (.IR a)], .BR (.IR r) =>
      emit (.Pbsrl r a); emit (.Pxorl_ri r (Wrd.repr 32 31))
  | "__builtin_clzl", [.BA (.IR a)], .BR (.IR r)
  | "__builtin_clzll", [.BA (.IR a)], .BR (.IR r) =>
      emit (.Pbsrq r a); emit (.Pxorl_ri r (Wrd.repr 32 63))
  | "__builtin_ctz", [.BA (.IR a)], .BR (.IR r) => emit (.Pbsfl r a)
  | "__builtin_ctzl", [.BA (.IR a)], .BR (.IR r)
  | "__builtin_ctzll", [.BA (.IR a)], .BR (.IR r) => emit (.Pbsfq r a)
  | "__builtin_fsqrt", [.BA (.FR a)], .BR (.FR r)
  | "__builtin_sqrt", [.BA (.FR a)], .BR (.FR r) => emit (.Psqrtsd r a)
  | "__builtin_fmadd", _, _ => expandFma args res .Pfmadd132 .Pfmadd213 .Pfmadd231
  | "__builtin_fmsub", _, _ => expandFma args res .Pfmsub132 .Pfmsub213 .Pfmsub231
  | "__builtin_fnmadd", _, _ => expandFma args res .Pfnmadd132 .Pfnmadd213 .Pfnmadd231
  | "__builtin_fnmsub", _, _ => expandFma args res .Pfnmsub132 .Pfnmsub213 .Pfnmsub231
  | "__builtin_read16_reversed", [.BA (.IR a)], .BR (.IR r) =>
      emit (.Pmovzw_rm r (linearAddr a 0)); emit (.Pbswap16 r)
  | "__builtin_read32_reversed", [.BA (.IR a)], .BR (.IR r) =>
      emit (.Pmovl_rm r (linearAddr a 0)); emit (.Pbswap32 r)
  | "__builtin_write16_reversed", [.BA (.IR a1), .BA (.IR a2)], _ =>
      let tmp := if a1 == .RCX then Asm.ireg.RDX else .RCX
      movIfNe tmp a2; emit (.Pbswap16 tmp); emit (.Pmovw_mr (linearAddr a1 0) tmp)
  | "__builtin_write32_reversed", [.BA (.IR a1), .BA (.IR a2)], _ =>
      let tmp := if a1 == .RCX then Asm.ireg.RDX else .RCX
      movIfNe tmp a2; emit (.Pbswap32 tmp); emit (.Pmovl_mr (linearAddr a1 0) tmp)
  | "__builtin_va_start", [.BA (.IR a)], _ => expandVaStart sig a
  | "__builtin_membar", [], _ => pure ()
  | "__builtin_nop", [], _ => emit .Pnop
  | "__builtin_unreachable", [], _ => pure ()
  | _, _, _ => throw s!"unrecognized builtin {name}"

/-- `fixup_funcall_elf64`: `%al` holds the number of vector registers used
by a variadic or unprototyped call. -/
private def fixupFuncall (sig : AST.signature) : E Unit := do
  if isVariadic sig || sig.sig_cc.cc_unproto then
    let (_, fr, _) := nextArgLocations sig.sig_args
    emit (.Pmovl_ri .RAX (Wrd.repr 32 fr))

private def expandInstruction (sig : AST.signature) : Asm.instruction → E Unit
  | .Pallocframe size _ ofsLink => do
      let (adjust, saveRegs) := spAdjustment sig size
      emit (.Psubq_ri .RSP (Wrd.repr 64 adjust))
      emit (.Pcfi_adjust (Wrd.repr 32 adjust))
      if let some save := saveRegs then
        emitLeaq .R10 (linearAddr .RSP save)
        emit (.Pcall_s 0 { sig_args := [], sig_res := .Xvoid, sig_cc := AST.cc_default })
      emitLeaq .RAX (linearAddr .RSP (adjust + 8))
      emit (.Pmovq_mr (linearAddr .RSP (Ptrofs.unsigned ofsLink)) .RAX)
      modify fun s => { s with stacksize := adjust + 8 }
  | .Pfreeframe size _ _ => do
      let (adjust, _) := spAdjustment sig size
      emit (.Paddq_ri .RSP (Wrd.repr 64 adjust))
  | i@(.Pjmp_s _ callee) | i@(.Pjmp_r _ callee) | i@(.Pcall_s _ callee)
  | i@(.Pcall_r _ callee) => do fixupFuncall callee; emit i
  | .Pbuiltin ef args res =>
      match ef with
      | .EF_builtin name _ => expandBuiltinInline sig name args res
      | .EF_vload chunk => expandVload chunk args res
      | .EF_vstore chunk => expandVstore chunk args
      | .EF_memcpy size _ => expandMemcpy size args
      | .EF_annot_val kind text targ => do
          emit (.Pbuiltin (.EF_annot kind text [targ]) args .BR_none)
          match args, res with
          | [.BA (.IR src)], .BR (.IR dst) => if dst != src then emit (.Pmov_rr dst src)
          | [.BA (.FR src)], .BR (.FR dst) => if dst != src then emit (.Pmovsd_ff dst src)
          | _, _ => throw "ill-formed __builtin_annot_intval"
      | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. => emit (.Pbuiltin ef args res)
      -- The port's `printf` builtin, printed as a call (`printBridge`).
      | .EF_external .. => emit (.Pbuiltin ef args res)
      | _ => throw "builtin outside Asmexpand's cases"
  | i => emit i

/-- The marker used for the call to `__compcert_va_saveregs` (identifier 0
is never a CompCert atom). -/
private def vaSaveregsId : AST.ident := 0

private def maxLabel (code : Asm.code) : Csyntax.label :=
  code.foldl (fun next i => match i with
    | .Plabel l => if l < next then next else l + 1
    | _ => next) 1

def expandFunction (f : Asm.function) : M Asm.function := do
  let (_, s) ← (f.fn_code.forM (expandInstruction f.fn_sig)).run
    { nextLabel := maxLabel f.fn_code }
  return { f with fn_code := s.code.toList }

/-! ## Printing -/

private structure PState where
  out : Array String := #[]
  counter : Nat := 100
  labels : List (Csyntax.label × Nat) := []
  lit64 : Array (Nat × Nat) := #[]
  lit32 : Array (Nat × Nat) := #[]
  jumptables : Array (Nat × List Csyntax.label) := #[]
  needMasks : Bool := false

private abbrev P := StateT PState M

private def out (s : String) : P Unit := modify fun st => { st with out := st.out.push s }
private def line (s : String) : P Unit := out ("\t" ++ s ++ "\n")

private def newPrintLabel : P Nat := do
  let st ← get
  set { st with counter := st.counter + 1 }
  return st.counter

private def translLabel (l : Csyntax.label) : P String := do
  match lookup (← get).labels l with
  | some n => return s!".L{n}"
  | none =>
      let n ← newPrintLabel
      modify fun st => { st with labels := (l, n) :: st.labels }
      return s!".L{n}"

private def labelLiteral64 (bits : Nat) : P Nat := do
  match ((← get).lit64.find? (·.1 == bits)) with
  | some (_, n) => return n
  | none =>
      let n ← newPrintLabel
      modify fun st => { st with lit64 := st.lit64.push (bits, n) }
      return n

private def labelLiteral32 (bits : Nat) : P Nat := do
  match ((← get).lit32.find? (·.1 == bits)) with
  | some (_, n) => return n
  | none =>
      let n ← newPrintLabel
      modify fun st => { st with lit32 := st.lit32.push (bits, n) }
      return n

private def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

private def ireg8 : Asm.ireg → String
  | .RAX => "%al" | .RBX => "%bl" | .RCX => "%cl" | .RDX => "%dl"
  | .RSI => "%sil" | .RDI => "%dil" | .RBP => "%bpl" | .RSP => "%spl"
  | .R8 => "%r8b" | .R9 => "%r9b" | .R10 => "%r10b" | .R11 => "%r11b"
  | .R12 => "%r12b" | .R13 => "%r13b" | .R14 => "%r14b" | .R15 => "%r15b"

private def ireg16 : Asm.ireg → String
  | .RAX => "%ax" | .RBX => "%bx" | .RCX => "%cx" | .RDX => "%dx"
  | .RSI => "%si" | .RDI => "%di" | .RBP => "%bp" | .RSP => "%sp"
  | .R8 => "%r8w" | .R9 => "%r9w" | .R10 => "%r10w" | .R11 => "%r11w"
  | .R12 => "%r12w" | .R13 => "%r13w" | .R14 => "%r14w" | .R15 => "%r15w"

private def ireg32 : Asm.ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx"
  | .RSI => "%esi" | .RDI => "%edi" | .RBP => "%ebp" | .RSP => "%esp"
  | .R8 => "%r8d" | .R9 => "%r9d" | .R10 => "%r10d" | .R11 => "%r11d"
  | .R12 => "%r12d" | .R13 => "%r13d" | .R14 => "%r14d" | .R15 => "%r15d"

private def ireg64 : Asm.ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx"
  | .RSI => "%rsi" | .RDI => "%rdi" | .RBP => "%rbp" | .RSP => "%rsp"
  | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"

private def freg : Asm.freg → String
  | .XMM0 => "%xmm0" | .XMM1 => "%xmm1" | .XMM2 => "%xmm2" | .XMM3 => "%xmm3"
  | .XMM4 => "%xmm4" | .XMM5 => "%xmm5" | .XMM6 => "%xmm6" | .XMM7 => "%xmm7"
  | .XMM8 => "%xmm8" | .XMM9 => "%xmm9" | .XMM10 => "%xmm10" | .XMM11 => "%xmm11"
  | .XMM12 => "%xmm12" | .XMM13 => "%xmm13" | .XMM14 => "%xmm14" | .XMM15 => "%xmm15"

private def symbolParen (info : AtomInfo) (id : AST.ident) : String :=
  let s := if id == vaSaveregsId then "__compcert_va_saveregs" else info.name id
  if s.startsWith "$" then s!"({s})" else s

private def symbolFunction (info : AtomInfo) (id : AST.ident) : String :=
  symbolParen info id ++
    (if id == vaSaveregsId || info.relocatable id then "@PLT" else "")

private def addressing (info : AtomInfo) (regName : Asm.ireg → String) (a : Asm.addrmode) : String :=
  let cst := match a.const with
    | .inl n => toString n
    | .inr (id, ofs) =>
        let ofs := Ptrofs.signed ofs
        if ofs = 0 then s!"{symbolParen info id}(%rip)"
        else s!"({info.name id} + {ofs})(%rip)"
  let regs := match a.base, a.ofs with
    | none, none => ""
    | some r1, none => s!"({regName r1})"
    | none, some (r2, sc) => s!"(,{regName r2},{sc})"
    | some r1, some (r2, sc) => s!"({regName r1},{regName r2},{sc})"
  cst ++ regs

private def condName : Asm.testcond → String
  | .Cond_e => "e" | .Cond_ne => "ne"
  | .Cond_b => "b" | .Cond_be => "be" | .Cond_ae => "ae" | .Cond_a => "a"
  | .Cond_l => "l" | .Cond_le => "le" | .Cond_ge => "ge" | .Cond_g => "g"
  | .Cond_p => "p" | .Cond_np => "np"

private def negCondName : Asm.testcond → String
  | .Cond_e => "ne" | .Cond_ne => "e"
  | .Cond_b => "ae" | .Cond_be => "a" | .Cond_ae => "b" | .Cond_a => "be"
  | .Cond_l => "ge" | .Cond_le => "g" | .Cond_ge => "l" | .Cond_g => "le"
  | .Cond_p => "np" | .Cond_np => "p"

private def i32 (n : I32) : Int := Wrd.signed n

/-! ### `%.18g`, for the comments CompCert prints after float constants -/

private def pow10 (n : Nat) : Nat := 10 ^ n

/-- C's `printf("%.18g", m * 2^e)` for `m > 0`, rounding half to even on the
exact binary value (glibc). -/
private def formatG18Finite (m : Nat) (e : Int) : String := Id.run do
  let (num, den) := if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
  -- X = floor(log10(num / den))
  let mut x : Int := 0
  if num ≥ den then
    let mut q := num / den
    while q ≥ 10 do q := q / 10; x := x + 1
  else
    let mut k := 0
    while num * pow10 k < den do k := k + 1
    x := -(k : Int)
  let shift := 17 - x
  let (n, d) := if shift ≥ 0 then (num * pow10 shift.toNat, den)
    else (num, den * pow10 (-shift).toNat)
  let mut q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q := q + 1
  if q == pow10 18 then q := pow10 17; x := x + 1
  let digits := String.ofList (Nat.toDigits 10 q)
  let stripZeros := fun (str : String) => String.ofList ((str.toList.reverse.dropWhile (· == '0')).reverse)
  if x < -4 || x ≥ 18 then
    let frac := stripZeros (digits.drop 1).toString
    let mant := (digits.take 1).toString ++ (if frac.isEmpty then "" else "." ++ frac)
    let ax := x.natAbs
    let expDigits := (if ax < 10 then "0" else "") ++ toString ax
    return mant ++ "e" ++ (if x < 0 then "-" else "+") ++ expDigits
  else if x ≥ 0 then
    let intPart := (digits.take (x.toNat + 1)).toString
    let frac := stripZeros (digits.drop (x.toNat + 1)).toString
    return intPart ++ (if frac.isEmpty then "" else "." ++ frac)
  else
    let frac := stripZeros (String.ofList (List.replicate ((-x).toNat - 1) '0') ++ digits)
    return "0." ++ frac

private def formatG18 (negative : Bool) (expBits mantBits : Nat) (expMax bias mantWidth : Nat) :
    String :=
  let sign := if negative then "-" else ""
  if expBits == expMax then sign ++ (if mantBits == 0 then "inf" else "nan")
  else if expBits == 0 && mantBits == 0 then sign ++ "0"
  else
    let (m, e) : Nat × Int :=
      if expBits == 0 then (mantBits, 1 - (bias : Int) - mantWidth)
      else (mantBits + 2 ^ mantWidth, (expBits : Int) - bias - mantWidth)
    sign ++ formatG18Finite m e

private def float64Comment (bits : Nat) : String :=
  formatG18 (bits / 2 ^ 63 == 1) ((bits / 2 ^ 52) % 2 ^ 11) (bits % 2 ^ 52) 2047 1023 52

private def float32Comment (bits : Nat) : String :=
  formatG18 (bits / 2 ^ 31 == 1) ((bits / 2 ^ 23) % 2 ^ 8) (bits % 2 ^ 23) 255 127 23

/-- `intconst64`: an immediate if it fits in 32 signed bits, otherwise a
RIP-relative operand in the literal pool. -/
private def intconst64 (n : I64) : P String := do
  let v := Wrd.signed n
  if -2147483648 ≤ v ∧ v ≤ 2147483647 then return s!"${v}"
  else
    let l ← labelLiteral64 (Wrd.unsigned n).toNat
    return s!".L{l}(%rip)"

/-! ### Annotations (`PrintAsmaux.annot_text`) -/

private def pregAnnot : Asm.preg → String
  | .IR r => ireg64 r
  | .FR r => freg r
  | _ => "<preg>"

private def annotArg (info : AtomInfo) : AST.builtin_arg Asm.preg → String
  | .BA x => pregAnnot x
  | .BA_int n => toString (Wrd.signed n)
  | .BA_long n => toString (Wrd.signed n)
  | .BA_float f => float64Comment (Wrd.unsigned (Float.to_bits f)).toNat
  | .BA_single f => float32Comment (Wrd.unsigned (Float32.to_bits f)).toNat
  | .BA_loadstack chunk ofs => s!"mem(esp + {Ptrofs.signed ofs}, {(Memdata.size_chunk chunk)})"
  | .BA_addrstack ofs => s!"(esp + {Ptrofs.signed ofs})"
  | .BA_loadglobal chunk id ofs =>
      s!"mem(\"{info.name id}\" + {Ptrofs.signed ofs}, {(Memdata.size_chunk chunk)})"
  | .BA_addrglobal id ofs => s!"(\"{info.name id}\" + {Ptrofs.signed ofs})"
  | .BA_splitlong hi lo => s!"({annotArg info hi} * 0x100000000 + {annotArg info lo})"
  | .BA_addptr a1 a2 => s!"({annotArg info a1} + {annotArg info a2})"

/-- `annot_text`: `%%` is `%`, `%n` the n-th argument. -/
private def annotText (info : AtomInfo) (text : String) (args : List (AST.builtin_arg Asm.preg)) :
    String := Id.run do
  let mut result := ""
  let mut chars := text.toList
  while !chars.isEmpty do
    match chars with
    | '%' :: '%' :: rest => result := result ++ "%"; chars := rest
    | '%' :: c :: rest =>
        if c.isDigit && c != '0' then
          let digits := (c :: rest).takeWhile Char.isDigit
          let n := (String.ofList digits).toNat!
          result := result ++ (match args[n - 1]? with
            | some a => annotArg info a
            | none => s!"<bad parameter %{String.ofList digits}>")
          chars := (c :: rest).drop digits.length
        else result := result.push '%'; chars := c :: rest
    | c :: rest => result := result.push c; chars := rest
    | [] => chars := []
  return result

/-- OCaml's `%S`: a string literal with OCaml's escapes. -/
private def ocamlQuoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n" else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat < 32 || c.toNat > 126 then
      let d := toString c.toNat
      "\\" ++ String.ofList (List.replicate (3 - d.length) '0') ++ d
    else c.toString) ++ "\""

/-! ### The `printf` bridge -/

private def callerSavedIregs : List Asm.ireg :=
  [.RAX, .RCX, .RDX, .RSI, .RDI, .R8, .R9, .R10, .R11]

private def allFregs : List Asm.freg :=
  [.XMM0, .XMM1, .XMM2, .XMM3, .XMM4, .XMM5, .XMM6, .XMM7,
   .XMM8, .XMM9, .XMM10, .XMM11, .XMM12, .XMM13, .XMM14, .XMM15]

private def align16 (n : Int) : Int := ((n + 15) / 16) * 16

/-- A call to a variadic external function presented as a builtin.  The Asm
semantics (`exec_step_builtin`) changes only the result register
(`destroyedByBuiltin (EF_external ..)` is empty), so every caller-saved
register other than the result is saved in the call area and restored. -/
private def printBridge (name : String) (sig : AST.signature)
    (args : List (AST.builtin_arg Asm.preg)) (res : AST.builtin_res Asm.preg) : P Unit := do
  unless isVariadic sig do throw s!"external builtin {name} is not variadic"
  let sources ← match args.length == sig.sig_args.length with
    | false => throw "external builtin: argument count"
    | true => (args.zip sig.sig_args).mapM fun
        | (.BA (.IR r), ty) => if isFloatType ty then throw "external builtin: argument class"
            else if r == .RSP then throw "external builtin: RSP argument" else pure (Sum.inl r)
        | (.BA (.FR r), ty) => if isFloatType ty then pure (Sum.inr r)
            else throw "external builtin: argument class"
        | _ => throw "external builtin: argument shape"
  let saved : List (Sum Asm.ireg Asm.freg) :=
    (callerSavedIregs.map Sum.inl ++ allFregs.map Sum.inr).filter fun reg =>
      match res, reg with
      | .BR (.IR d), .inl r => r != d
      | .BR (.FR d), .inr r => r != d
      | _, _ => true
  -- Layout of the call area: outgoing stack arguments, copies of the
  -- arguments, saved registers.
  let (_, _, stackBytes) := nextArgLocations sig.sig_args
  let tempBase := stackBytes
  let saveBase := tempBase + 8 * sources.length
  let size := align16 (saveBase + 8 * saved.length)
  let store := fun (reg : Sum Asm.ireg Asm.freg) (slot : Int) => match reg with
    | .inl r => line s!"movq\t{ireg64 r}, {slot}(%rsp)"
    | .inr r => line s!"movsd\t{freg r}, {slot}(%rsp)"
  let load := fun (reg : Sum Asm.ireg Asm.freg) (slot : Int) => match reg with
    | .inl r => line s!"movq\t{slot}(%rsp), {ireg64 r}"
    | .inr r => line s!"movsd\t{slot}(%rsp), {freg r}"
  line s!"subq\t${size}, %rsp"
  for (reg, i) in saved.zipIdx do store reg (saveBase + 8 * i)
  for (reg, i) in sources.zipIdx do store reg (tempBase + 8 * i)
  let intRegs : List Asm.ireg := [.RDI, .RSI, .RDX, .RCX, .R8, .R9]
  let floatRegs : List Asm.freg := [.XMM0, .XMM1, .XMM2, .XMM3, .XMM4, .XMM5, .XMM6, .XMM7]
  let mut ir := 0
  let mut fr := 0
  let mut stack := 0
  for (reg, i) in sources.zipIdx do
    let slot := tempBase + 8 * i
    match reg with
    | .inl _ =>
        if h : ir < intRegs.length then load (.inl intRegs[ir]) slot; ir := ir + 1
        else
          line s!"movq\t{slot}(%rsp), %r11"; line s!"movq\t%r11, {8 * stack}(%rsp)"
          stack := stack + 1
    | .inr _ =>
        if h : fr < floatRegs.length then load (.inr floatRegs[fr]) slot; fr := fr + 1
        else
          line s!"movq\t{slot}(%rsp), %r11"; line s!"movq\t%r11, {8 * stack}(%rsp)"
          stack := stack + 1
  line s!"movl\t${fr}, %eax"
  line s!"call\t{name}@PLT"
  match res with
  | .BR_none => pure ()
  | .BR (.IR .RAX) => pure ()
  | .BR (.IR d) =>
      if isFloatType sig.sig_res then throw "external builtin: result class"
      else if sig.sig_res == .Xlong || sig.sig_res == .Xptr || sig.sig_res == .Xany64 then
        line s!"movq\t%rax, {ireg64 d}"
      else line s!"movl\t%eax, {ireg32 d}"
  | .BR (.FR .XMM0) => pure ()
  | .BR (.FR d) =>
      if isFloatType sig.sig_res then line s!"movapd\t%xmm0, {freg d}"
      else throw "external builtin: result class"
  | _ => throw "external builtin: result shape"
  for (reg, i) in saved.zipIdx do load reg (saveBase + 8 * i)
  line s!"addq\t${size}, %rsp"

/-! ### Instructions (`TargetPrinter.print_instruction`) -/

private def printInstruction (info : AtomInfo) : Asm.instruction → P Unit
  | .Pmov_rr rd r1 => line s!"movq\t{ireg64 r1}, {ireg64 rd}"
  | .Pmovl_ri rd n => line s!"movl\t${i32 n}, {ireg32 rd}"
  | .Pmovq_ri rd n => do
      let u := (Wrd.unsigned n).toNat
      let v := Wrd.signed n
      if u < 2 ^ 32 then line s!"movl\t${u}, {ireg32 rd}"
      else if -2147483648 ≤ v ∧ v ≤ 2147483647 then line s!"movq\t${v}, {ireg64 rd}"
      else line s!"movabsq\t${v}, {ireg64 rd}"
  | .Pmov_rs rd id => line s!"movq    {symbolParen info id}@GOTPCREL(%rip), {ireg64 rd}"
  | .Pmovl_rm rd a => line s!"movl\t{addressing info ireg64 a}, {ireg32 rd}"
  | .Pmovq_rm rd a => line s!"movq\t{addressing info ireg64 a}, {ireg64 rd}"
  | .Pmov_rm_a rd a => line s!"movq\t{addressing info ireg64 a}, {ireg64 rd}"
  | .Pmovl_mr a r1 => line s!"movl\t{ireg32 r1}, {addressing info ireg64 a}"
  | .Pmovq_mr a r1 => line s!"movq\t{ireg64 r1}, {addressing info ireg64 a}"
  | .Pmov_mr_a a r1 => line s!"movq\t{ireg64 r1}, {addressing info ireg64 a}"
  | .Pmovsd_ff rd r1 => line s!"movapd\t{freg r1}, {freg rd}"
  | .Pmovsd_fi rd n => do
      let bits := (Wrd.unsigned (Float.to_bits n)).toNat
      let l ← labelLiteral64 bits
      line s!"movsd\t.L{l}(%rip), {freg rd} # {float64Comment bits}"
  | .Pmovsd_fm rd a | .Pmovsd_fm_a rd a => line s!"movsd\t{addressing info ireg64 a}, {freg rd}"
  | .Pmovsd_mf a r1 | .Pmovsd_mf_a a r1 => line s!"movsd\t{freg r1}, {addressing info ireg64 a}"
  | .Pmovss_fi rd n => do
      let bits := (Wrd.unsigned (Float32.to_bits n)).toNat
      let l ← labelLiteral32 bits
      line s!"movss\t.L{l}(%rip), {freg rd} # {float32Comment bits}"
  | .Pmovss_fm rd a => line s!"movss\t{addressing info ireg64 a}, {freg rd}"
  | .Pmovss_mf a r1 => line s!"movss\t{freg r1}, {addressing info ireg64 a}"
  | .Pfldl_m a => line s!"fldl\t{addressing info ireg64 a}"
  | .Pfstpl_m a => line s!"fstpl\t{addressing info ireg64 a}"
  | .Pflds_m a => line s!"flds\t{addressing info ireg64 a}"
  | .Pfstps_m a => line s!"fstps\t{addressing info ireg64 a}"
  | .Pmovb_mr a r1 => line s!"movb\t{ireg8 r1}, {addressing info ireg64 a}"
  | .Pmovw_mr a r1 => line s!"movw\t{ireg16 r1}, {addressing info ireg64 a}"
  | .Pmovzb_rr rd r1 => line s!"movzbl\t{ireg8 r1}, {ireg32 rd}"
  | .Pmovzb_rm rd a => line s!"movzbl\t{addressing info ireg64 a}, {ireg32 rd}"
  | .Pmovsb_rr rd r1 => line s!"movsbl\t{ireg8 r1}, {ireg32 rd}"
  | .Pmovsb_rm rd a => line s!"movsbl\t{addressing info ireg64 a}, {ireg32 rd}"
  | .Pmovzw_rr rd r1 => line s!"movzwl\t{ireg16 r1}, {ireg32 rd}"
  | .Pmovzw_rm rd a => line s!"movzwl\t{addressing info ireg64 a}, {ireg32 rd}"
  | .Pmovsw_rr rd r1 => line s!"movswl\t{ireg16 r1}, {ireg32 rd}"
  | .Pmovsw_rm rd a => line s!"movswl\t{addressing info ireg64 a}, {ireg32 rd}"
  | .Pmovzl_rr rd r1 => line s!"movl\t{ireg32 r1}, {ireg32 rd}"
  | .Pmovsl_rr rd r1 => line s!"movslq\t{ireg32 r1}, {ireg64 rd}"
  | .Pmovls_rr _ => pure ()
  | .Pcvtsd2ss_ff rd r1 => line s!"cvtsd2ss {freg r1}, {freg rd}"
  | .Pcvtss2sd_ff rd r1 => line s!"cvtss2sd {freg r1}, {freg rd}"
  | .Pcvttsd2si_rf rd r1 => line s!"cvttsd2si {freg r1}, {ireg32 rd}"
  | .Pcvtsi2sd_fr rd r1 => line s!"cvtsi2sd {ireg32 r1}, {freg rd}"
  | .Pcvttss2si_rf rd r1 => line s!"cvttss2si {freg r1}, {ireg32 rd}"
  | .Pcvtsi2ss_fr rd r1 => line s!"cvtsi2ss {ireg32 r1}, {freg rd}"
  | .Pcvttsd2sl_rf rd r1 => line s!"cvttsd2si {freg r1}, {ireg64 rd}"
  | .Pcvtsl2sd_fr rd r1 => line s!"cvtsi2sdq {ireg64 r1}, {freg rd}"
  | .Pcvttss2sl_rf rd r1 => line s!"cvttss2si {freg r1}, {ireg64 rd}"
  | .Pcvtsl2ss_fr rd r1 => line s!"cvtsi2ssq {ireg64 r1}, {freg rd}"
  | .Pleal rd a => line s!"leal\t{addressing info ireg32 a}, {ireg32 rd}"
  | .Pleaq rd a => line s!"leaq\t{addressing info ireg64 a}, {ireg64 rd}"
  | .Pnegl rd => line s!"negl\t{ireg32 rd}"
  | .Pnegq rd => line s!"negq\t{ireg64 rd}"
  | .Paddl_ri rd n => line s!"addl\t${i32 n}, {ireg32 rd}"
  | .Paddq_ri rd n => do line s!"addq\t{← intconst64 n}, {ireg64 rd}"
  | .Psubl_rr rd r1 => line s!"subl\t{ireg32 r1}, {ireg32 rd}"
  | .Psubq_rr rd r1 => line s!"subq\t{ireg64 r1}, {ireg64 rd}"
  | .Pimull_rr rd r1 => line s!"imull\t{ireg32 r1}, {ireg32 rd}"
  | .Pimulq_rr rd r1 => line s!"imulq\t{ireg64 r1}, {ireg64 rd}"
  | .Pimull_ri rd n => line s!"imull\t${i32 n}, {ireg32 rd}"
  | .Pimulq_ri rd n => do line s!"imulq\t{← intconst64 n}, {ireg64 rd}"
  | .Pimull_r r1 => line s!"imull\t{ireg32 r1}"
  | .Pimulq_r r1 => line s!"imulq\t{ireg64 r1}"
  | .Pmull_r r1 => line s!"mull\t{ireg32 r1}"
  | .Pmulq_r r1 => line s!"mulq\t{ireg64 r1}"
  | .Pcltd => line "cltd"
  | .Pcqto => line "cqto"
  | .Pdivl r1 => line s!"divl\t{ireg32 r1}"
  | .Pdivq r1 => line s!"divq\t{ireg64 r1}"
  | .Pidivl r1 => line s!"idivl\t{ireg32 r1}"
  | .Pidivq r1 => line s!"idivq\t{ireg64 r1}"
  | .Pandl_rr rd r1 => line s!"andl\t{ireg32 r1}, {ireg32 rd}"
  | .Pandq_rr rd r1 => line s!"andq\t{ireg64 r1}, {ireg64 rd}"
  | .Pandl_ri rd n => line s!"andl\t${i32 n}, {ireg32 rd}"
  | .Pandq_ri rd n => do line s!"andq\t{← intconst64 n}, {ireg64 rd}"
  | .Porl_rr rd r1 => line s!"orl\t{ireg32 r1}, {ireg32 rd}"
  | .Porq_rr rd r1 => line s!"orq\t{ireg64 r1}, {ireg64 rd}"
  | .Porl_ri rd n => line s!"orl\t${i32 n}, {ireg32 rd}"
  | .Porq_ri rd n => do line s!"orq\t{← intconst64 n}, {ireg64 rd}"
  | .Pxorl_r rd => line s!"xorl\t{ireg32 rd}, {ireg32 rd}"
  | .Pxorq_r rd => line s!"xorq\t{ireg64 rd}, {ireg64 rd}"
  | .Pxorl_rr rd r1 => line s!"xorl\t{ireg32 r1}, {ireg32 rd}"
  | .Pxorq_rr rd r1 => line s!"xorq\t{ireg64 r1}, {ireg64 rd}"
  | .Pxorl_ri rd n => line s!"xorl\t${i32 n}, {ireg32 rd}"
  | .Pxorq_ri rd n => do line s!"xorq\t{← intconst64 n}, {ireg64 rd}"
  | .Pnotl rd => line s!"notl\t{ireg32 rd}"
  | .Pnotq rd => line s!"notq\t{ireg64 rd}"
  | .Psall_rcl rd => line s!"sall\t%cl, {ireg32 rd}"
  | .Psalq_rcl rd => line s!"salq\t%cl, {ireg64 rd}"
  | .Psall_ri rd n => line s!"sall\t${i32 n}, {ireg32 rd}"
  | .Psalq_ri rd n => line s!"salq\t${i32 n}, {ireg64 rd}"
  | .Pshrl_rcl rd => line s!"shrl\t%cl, {ireg32 rd}"
  | .Pshrq_rcl rd => line s!"shrq\t%cl, {ireg64 rd}"
  | .Pshrl_ri rd n => line s!"shrl\t${i32 n}, {ireg32 rd}"
  | .Pshrq_ri rd n => line s!"shrq\t${i32 n}, {ireg64 rd}"
  | .Psarl_rcl rd => line s!"sarl\t%cl, {ireg32 rd}"
  | .Psarq_rcl rd => line s!"sarq\t%cl, {ireg64 rd}"
  | .Psarl_ri rd n => line s!"sarl\t${i32 n}, {ireg32 rd}"
  | .Psarq_ri rd n => line s!"sarq\t${i32 n}, {ireg64 rd}"
  | .Pshld_ri rd r1 n => line s!"shldl\t${i32 n}, {ireg32 r1}, {ireg32 rd}"
  | .Prorl_ri rd n => line s!"rorl\t${i32 n}, {ireg32 rd}"
  | .Prorq_ri rd n => line s!"rorq\t${i32 n}, {ireg64 rd}"
  | .Pcmpl_rr r1 r2 => line s!"cmpl\t{ireg32 r2}, {ireg32 r1}"
  | .Pcmpq_rr r1 r2 => line s!"cmpq\t{ireg64 r2}, {ireg64 r1}"
  | .Pcmpl_ri r1 n => line s!"cmpl\t${i32 n}, {ireg32 r1}"
  | .Pcmpq_ri r1 n => do line s!"cmpq\t{← intconst64 n}, {ireg64 r1}"
  | .Ptestl_rr r1 r2 => line s!"testl\t{ireg32 r2}, {ireg32 r1}"
  | .Ptestq_rr r1 r2 => line s!"testq\t{ireg64 r2}, {ireg64 r1}"
  | .Ptestl_ri r1 n => line s!"testl\t${i32 n}, {ireg32 r1}"
  -- CompCert prints `testl` here, which GNU as rejects with a 64-bit
  -- register; Asmgen never emits `Ptestq_ri`.
  | .Ptestq_ri r1 n => do line s!"testq\t{← intconst64 n}, {ireg64 r1}"
  | .Pcmov c rd r1 => line s!"cmov{condName c}\t{ireg64 r1}, {ireg64 rd}"
  | .Psetcc c rd => do
      line s!"set{condName c}\t{ireg8 rd}"
      line s!"movzbl\t{ireg8 rd}, {ireg32 rd}"
  | .Paddd_ff rd r1 => line s!"addsd\t{freg r1}, {freg rd}"
  | .Psubd_ff rd r1 => line s!"subsd\t{freg r1}, {freg rd}"
  | .Pmuld_ff rd r1 => line s!"mulsd\t{freg r1}, {freg rd}"
  | .Pdivd_ff rd r1 => line s!"divsd\t{freg r1}, {freg rd}"
  | .Pnegd rd => do
      modify fun st => { st with needMasks := true }
      line s!"xorpd\t__negd_mask(%rip), {freg rd}"
  | .Pabsd rd => do
      modify fun st => { st with needMasks := true }
      line s!"andpd\t__absd_mask(%rip), {freg rd}"
  | .Pcomisd_ff r1 r2 => line s!"comisd\t{freg r2}, {freg r1}"
  | .Pxorpd_f rd => line s!"xorpd\t{freg rd}, {freg rd}"
  | .Padds_ff rd r1 => line s!"addss\t{freg r1}, {freg rd}"
  | .Psubs_ff rd r1 => line s!"subss\t{freg r1}, {freg rd}"
  | .Pmuls_ff rd r1 => line s!"mulss\t{freg r1}, {freg rd}"
  | .Pdivs_ff rd r1 => line s!"divss\t{freg r1}, {freg rd}"
  | .Pnegs rd => do
      modify fun st => { st with needMasks := true }
      line s!"xorpd\t__negs_mask(%rip), {freg rd}"
  | .Pabss rd => do
      modify fun st => { st with needMasks := true }
      line s!"andpd\t__abss_mask(%rip), {freg rd}"
  | .Pcomiss_ff r1 r2 => line s!"comiss\t{freg r2}, {freg r1}"
  | .Pxorps_f rd => line s!"xorpd\t{freg rd}, {freg rd}"
  | .Pjmp_l l => do line s!"jmp\t{← translLabel l}"
  | .Pjmp_s f _ => line s!"jmp\t{symbolFunction info f}"
  | .Pjmp_r r _ => line s!"jmp\t*{ireg64 r}"
  | .Pjcc c l => do line s!"j{condName c}\t{← translLabel l}"
  | .Pjcc2 c1 c2 l => do
      let target ← translLabel l
      let skip ← newPrintLabel
      line s!"j{negCondName c1}\t.L{skip}"
      line s!"j{condName c2}\t{target}"
      out s!".L{skip}:\n"
  | .Pjmptbl r tbl => do
      let l ← newPrintLabel
      modify fun st => { st with jumptables := st.jumptables.push (l, tbl) }
      let (tmp1, tmp2) := if r == .RAX then (Asm.ireg.RDX, Asm.ireg.RAX) else (.RAX, .RDX)
      line s!"leaq\t.L{l}(%rip), {ireg64 tmp1}"
      line s!"movslq\t({ireg64 tmp1}, {ireg64 r}, 4), {ireg64 tmp2}"
      line s!"addq\t{ireg64 tmp2}, {ireg64 tmp1}"
      line s!"jmp\t*{ireg64 tmp1}"
  | .Pcall_s f _ => line s!"call\t{symbolFunction info f}"
  | .Pcall_r r _ => line s!"call\t*{ireg64 r}"
  | .Pret => line "ret"
  -- Spelled `"  \tadcl"`, as in TargetPrinter (32-bit paths only).
  | .Padcl_ri rd n => out s!"  \tadcl\t${i32 n}, {ireg32 rd}\n"
  | .Padcl_rr rd r1 => out s!"  \tadcl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Paddl_rr rd r1 => line s!"addl\t{ireg32 r1}, {ireg32 rd}"
  | .Paddl_mi a n => line s!"addl\t${i32 n}, {addressing info ireg64 a}"
  | .Pbsfl rd r1 => line s!"bsfl\t{ireg32 r1}, {ireg32 rd}"
  | .Pbsfq rd r1 => line s!"bsfq\t{ireg64 r1}, {ireg64 rd}"
  | .Pbsrl rd r1 => line s!"bsrl\t{ireg32 r1}, {ireg32 rd}"
  | .Pbsrq rd r1 => line s!"bsrq\t{ireg64 r1}, {ireg64 rd}"
  | .Pbswap64 rd => line s!"bswap\t{ireg64 rd}"
  | .Pbswap32 rd => line s!"bswap\t{ireg32 rd}"
  | .Pbswap16 rd => line s!"rolw\t$8, {ireg16 rd}"
  | .Pcfi_adjust n => line s!".cfi_adjust_cfa_offset\t{i32 n}"
  | .Pfmadd132 rd a1 a2 => line s!"vfmadd132sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfmadd213 rd a1 a2 => line s!"vfmadd213sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfmadd231 rd a1 a2 => line s!"vfmadd231sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfmsub132 rd a1 a2 => line s!"vfmsub132sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfmsub213 rd a1 a2 => line s!"vfmsub213sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfmsub231 rd a1 a2 => line s!"vfmsub231sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmadd132 rd a1 a2 => line s!"vfnmadd132sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmadd213 rd a1 a2 => line s!"vfnmadd213sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmadd231 rd a1 a2 => line s!"vfnmadd231sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmsub132 rd a1 a2 => line s!"vfnmsub132sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmsub213 rd a1 a2 => line s!"vfnmsub213sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pfnmsub231 rd a1 a2 => line s!"vfnmsub231sd\t{freg a2}, {freg a1}, {freg rd}"
  | .Pmaxsd rd a1 => line s!"maxsd\t{freg a1}, {freg rd}"
  | .Pminsd rd a1 => line s!"minsd\t{freg a1}, {freg rd}"
  | .Pmovb_rm rd a => line s!"movb\t{addressing info ireg64 a}, {ireg8 rd}"
  | .Pmovq_rf rd r1 => line s!"movq\t{freg r1}, {ireg64 rd}"
  | .Pmovsq_mr a r1 => line s!"movq\t{freg r1}, {addressing info ireg64 a}"
  | .Pmovsq_rm rd a => line s!"movq\t{addressing info ireg64 a}, {freg rd}"
  | .Pmovsb => line "movsb"
  | .Pmovsw => line "movsw"
  | .Pmovw_rm rd a => line s!"movw\t{addressing info ireg64 a}, {ireg16 rd}"
  | .Pnop => line "nop"
  | .Prep_movsl => line "rep\tmovsl"
  | .Psbbl_rr rd r1 => line s!"sbbl\t{ireg32 r1}, {ireg32 rd}"
  | .Psqrtsd rd r1 => line s!"sqrtsd\t{freg r1}, {freg rd}"
  | .Psubl_ri rd n => line s!"subl\t${i32 n}, {ireg32 rd}"
  | .Psubq_ri rd n => do line s!"subq\t{← intconst64 n}, {ireg64 rd}"
  | .Plabel l => do out s!"{← translLabel l}:\n"
  | .Pallocframe .. | .Pfreeframe .. => throw "unexpanded Pallocframe/Pfreeframe"
  | .Pbuiltin ef args res =>
      match ef with
      | .EF_annot kind text _ =>
          if kind == 1 then out s!"# annotation: {ocamlQuoted (annotText info text args)}\n"
          else throw "aiT annotations (__builtin_ais_annot) are outside the printer's coverage"
      | .EF_debug .. => pure ()
      | .EF_external name sig => printBridge name sig args res
      | _ => throw "builtin outside the printer's coverage (inline assembly?)"

/-! ### Functions and data (`PrintAsm`) -/

private def splitlong (n : Nat) : Nat × Nat := (n % 2 ^ 32, n / 2 ^ 32)

/-- `TargetPrinter.ELF_System.name_of_section`, with `-fcommon` (CompCert's
default): an uninitialised variable in a data or constant section is
`COMM`. -/
private def nameOfSection : SectionName → M String
  | .text => pure ".text"
  | .data .uninit | .smallData .uninit | .const .uninit | .smallConst .uninit => pure "COMM"
  | .data _ | .smallData _ => pure ".data"
  -- Spelled with spaces, as in `TargetPrinter.ELF_System.name_of_section`.
  | .const .reloc | .smallConst .reloc => pure ".section    .data.rel.ro,\"aw\",@progbits"
  | .const _ | .smallConst _ => pure ".section      .rodata"
  | .string 0 => pure ".section\t.rodata"
  | .string n =>
      if n == 1 || n == 2 || n == 4 then pure s!".section\t.rodata.str{n}.{n},\"aMS\",@progbits,{n}"
      else throw s!"string section of size {n}"
  | .literal 0 => pure ".section\t.rodata"
  | .literal n =>
      if n == 4 || n == 8 || n == 16 then pure s!".section\t.rodata.cst{n},\"aM\",@progbits,{n}"
      else throw s!"literal section of size {n}"
  | .jumptable => pure ".section\t.rodata"
  | .user name w x =>
      pure s!".section\t\"{name}\",\"a{if w then "w" else ""}{if x then "x" else ""}\",@progbits"

/-- `Sections.with_size`. -/
private def withSize (size : Nat) : SectionName → SectionName
  | .string _ => .string size
  | .literal _ => .literal size
  | sec => sec

private def printSection (sec : SectionName) : P Unit := do
  line (← (nameOfSection sec : M String))

/-- `PrintAsm.emit_constants`. -/
private def emitConstants (lit : SectionName) : P Unit := do
  let st ← get
  if !st.lit64.isEmpty then
    printSection (withSize 8 lit)
    line ".align\t8"
    for (bits, l) in st.lit64 do
      let (lo, hi) := splitlong bits
      out s!".L{l}:\t.long\t{hex lo}, {hex hi}\n"
  if !st.lit32.isEmpty then
    printSection (withSize 4 lit)
    line ".align\t4"
    for (bits, l) in st.lit32 do
      out s!".L{l}:\t.long\t{hex bits}\n"
  modify fun st => { st with lit64 := #[], lit32 := #[] }

/-- `TargetPrinter.print_jumptable`.  CompCert prepends each new table to
its list (`jumptables := (l, tbl) :: !jumptables`), so tables come out in
reverse order of creation. -/
private def printJumptables (jmptbl : SectionName) : P Unit := do
  let tables := (← get).jumptables
  if !tables.isEmpty then
    printSection jmptbl
    line ".align\t4"
    for (l, tbl) in tables.reverse do
      out s!".L{l}:"
      for target in tbl do
        line s!".long\t{← translLabel target} - .L{l}"
  modify fun st => { st with jumptables := #[] }

/-- `PrintAsm.print_function`. -/
private def printFunction (info : AtomInfo) (id : AST.ident) (f : Asm.function) : P Unit := do
  modify fun st => { st with labels := [] }
  let name := info.name id
  let (text, lit, jmptbl) := match info.sections id with
    | [t, l, j] => (t, l, j)
    | _ => (.text, .literal 0, .jumptable)
  printSection text
  line ".align\t16"
  if !info.isStatic id then line s!".globl {name}"
  out s!"{name}:\n"
  line ".cfi_startproc"
  let f ← (expandFunction f : M Asm.function)
  for i in f.fn_code do printInstruction info i
  line ".cfi_endproc"
  line s!".type\t{name}, @function"
  line s!".size\t{name}, . - {name}"
  emitConstants lit
  printJumptables jmptbl

private def stringOfInit (data : List AST.init_data) : Option String := do
  let chars ← data.mapM fun
    | .Init_int8 n => some (Wrd.unsigned n).toNat
    | _ => none
  return String.join <| chars.map fun c =>
    if 32 ≤ c ∧ c ≤ 126 ∧ c ≠ 34 ∧ c ≠ 92 then (Char.ofNat c).toString
    else
      let d := Nat.toDigits 8 c
      "\\" ++ String.ofList (List.replicate (3 - d.length) '0' ++ d)

private def printInit (info : AtomInfo) : AST.init_data → P Unit
  | .Init_int8 n => line s!".byte\t{Wrd.signed n}"
  | .Init_int16 n => line s!".short\t{Wrd.signed n}"
  | .Init_int32 n => line s!".long\t{Wrd.signed n}"
  | .Init_int64 n => do
      let (lo, hi) := splitlong (Wrd.unsigned n).toNat
      line s!".long\t{hex lo}, {hex hi}"
  | .Init_float32 f => do
      let bits := (Wrd.unsigned (Float32.to_bits f)).toNat
      line s!".long\t{hex bits} # {float32Comment bits}"
  | .Init_float64 f => do
      let bits := (Wrd.unsigned (Float.to_bits f)).toNat
      let (lo, hi) := splitlong bits
      line s!".long\t{hex lo}, {hex hi} # {float64Comment bits}"
  | .Init_space n => if n > 0 then line s!".space\t{n}" else pure ()
  | .Init_addrof id ofs => do
      let ofs := Ptrofs.signed ofs
      line s!".quad\t{info.name id}{if ofs = 0 then "" else s!" + {ofs}"}"

/-- `PrintAsm.print_var`. -/
private def printVar (info : AtomInfo) (id : AST.ident) (v : AST.globvar Unit) : P Unit := do
  if v.gvar_init.isEmpty then return
  let name := info.name id
  let sec := match info.sections id with
    | [s] => s
    | _ => .data .init
  let align := (info.alignment id).getD 8
  let nameSec ← (nameOfSection sec : M String)
  if nameSec == "COMM" then
    let size ← match v.gvar_init with
      | [.Init_space n] => pure n
      | _ => (throw "common symbol with an initialiser" : M Int)
    if info.isStatic id then line s!".local\t{name}"
    line s!".comm\t{name}, {size}, {align}"
  else
    line nameSec
    line s!".align\t{align}"
    if !info.isStatic id then line s!".globl\t{name}"
    out s!"{name}:\n"
    match isStringLiteralName name, stringOfInit v.gvar_init with
    | true, some text => line s!".ascii\t\"{text}\""
    | _, _ => for d in v.gvar_init do printInit info d
    line s!".type\t{name}, @object"
    line s!".size\t{name}, . - {name}"

private def printEpilogue : P Unit := do
  if (← get).needMasks then
    line ".section\t.rodata.cst16,\"aM\",@progbits,16"
    line ".align\t16"
    out "__negd_mask:\t.quad   0x8000000000000000, 0\n"
    out "__absd_mask:\t.quad   0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF\n"
    out "__negs_mask:\t.long   0x80000000, 0, 0, 0\n"
    out "__abss_mask:\t.long   0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF\n"

/-- Print an Asm program as CompCert's `PrintAsm.print_program` does for
x86-64 ELF (without `-g`).  `atoms` is the front end's atom table
(`cpass2sexp-x86 -atoms`); see `AtomInfo.ofProgram` for what is
approximated without it. -/
def program (source : Load.LoadedProgram) (p : Asm.program)
    (atoms : Option (List AtomEntry) := none) : Except String String := do
  let info ← AtomInfo.ofProgram source p atoms
  let body : P Unit := do
    out "# File generated by CompCertLean (CompCert 3.17 x86-64 ELF printer)\n"
    for (id, def_) in p.prog_defs do
      match def_ with
      | .Gfun (.Internal f) => if !info.isoInline id then printFunction info id f
      | .Gfun (.External _) => pure ()
      | .Gvar v => printVar info id v
    printEpilogue
    out "\n\t.section .note.GNU-stack,\"\",%progbits\n"
  let (_, st) ← body.run {}
  return String.join st.out.toList

end CompCert.X86AsmPrintELF
