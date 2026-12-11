-- Derived from CompCert 3.17 (x86/Asmexpand.ml):
-- Copyright Institut National de Recherche en Informatique et en Automatique (INRIA)
-- and AbsInt Angewandte Informatik GmbH.
-- Lean port and modifications: Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import CompCert.lean.exec.X86AsmPrintFloatFragment
import CompCert.x86.Asmgen

/-! Lean-only, no Rocq counterpart: extended fail-closed GNU x86-64 printer for the larger
    native smoke corpus. Outside the theorem. -/

/-!
# Extended fail-closed GNU x86-64 assembly printer

Testing-only, separate from `X86AsmPrint`: unsupported constructors are errors, never
approximations.
-/

namespace CompCert.X86AsmPrintExtended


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

private def line (text : String) : String := "\t" ++ text ++ "\n"

private def externalName : AST.external_function → Option String
  | .EF_external name _ | .EF_builtin name _ | .EF_runtime name _ => some name
  | .EF_malloc => some "malloc"
  | .EF_free => some "free"
  | _ => none

private def externalNameAt (id : AST.ident) : List (AST.ident × AST.globdef Asm.fundef Unit) → Option String
  | [] => none
  | (id', .Gfun (.External ef)) :: rest =>
      if id = id' then externalName ef else externalNameAt id rest
  | _ :: rest => externalNameAt id rest

private def symbol (p : Asm.program) (id : AST.ident) : String :=
  if id = p.prog_main then "main"
  else (externalNameAt id p.prog_defs).getD s!"__compcertlean_{id}"

private def signedOffset (offset : Int) : String :=
  if offset = 0 then "" else if offset < 0 then toString offset else "+" ++ toString offset

private def addressWith (p : Asm.program) (regName : Asm.ireg → String)
    (address : Asm.addrmode) : Except String String := do
  match address.const with
  | .inr (id, offset) =>
      if address.base.isSome || address.ofs.isSome then
        throw "symbolic address combined with base/index is outside the extended smoke fragment"
      return s!"{symbol p id}{signedOffset (Ptrofs.signed offset)}(%rip)"
  | .inl displacement =>
      let suffix := match address.base, address.ofs with
        | none, none => ""
        | some base, none => s!"({regName base})"
        | none, some (index, scale) => s!"(,{regName index},{scale})"
        | some base, some (index, scale) =>
            s!"({regName base},{regName index},{scale})"
      return s!"{displacement}{suffix}"

private def condition : Asm.testcond → String
  | .Cond_e => "e" | .Cond_ne => "ne"
  | .Cond_b => "b" | .Cond_be => "be" | .Cond_ae => "ae" | .Cond_a => "a"
  | .Cond_l => "l" | .Cond_le => "le" | .Cond_ge => "ge" | .Cond_g => "g"
  | .Cond_p => "p" | .Cond_np => "np"

private def negCondition : Asm.testcond → String
  | .Cond_e => "ne" | .Cond_ne => "e"
  | .Cond_b => "ae" | .Cond_be => "a" | .Cond_ae => "b" | .Cond_a => "be"
  | .Cond_l => "ge" | .Cond_le => "g" | .Cond_ge => "l" | .Cond_g => "le"
  | .Cond_p => "np" | .Cond_np => "p"

private def localLabel (functionId : AST.ident) (label : Asm.label) : String :=
  s!".Lcompcertlean_{functionId}_{label}"

private def align (n alignment : Int) : Int :=
  ((n + alignment - 1) / alignment) * alignment

private def stackAdjustment (size : Int) : Int := align size 16 - 8

private def integerArgumentType : AST.xtype → Bool
  | .Xbool | .Xint8signed | .Xint8unsigned | .Xint16signed | .Xint16unsigned
  | .Xint | .Xlong | .Xptr | .Xany32 | .Xany64 => true
  | .Xfloat | .Xsingle | .Xvoid => false

private def floatArgumentType : AST.xtype → Bool
  | .Xfloat | .Xsingle => true
  | _ => false

private inductive AbiSource where
  | int (reg : Asm.ireg)
  | float (reg : Asm.freg)

private structure AbiArgument where
  ty : AST.xtype
  source : AbiSource

private def builtinArgs : List (AST.builtin_arg Asm.preg) → List AST.xtype →
    Option (List AbiArgument)
  | [], [] => some []
  | .BA (.IR reg) :: args, ty :: types =>
      if integerArgumentType ty then
        return ⟨ty, .int reg⟩ :: (← builtinArgs args types)
      else none
  | .BA (.FR reg) :: args, ty :: types =>
      if floatArgumentType ty then
        return ⟨ty, .float reg⟩ :: (← builtinArgs args types)
      else none
  | _, _ => none

private def integerParamRegs : List Asm.ireg :=
  [.RDI, .RSI, .RDX, .RCX, .R8, .R9]

private def floatParamRegs : List Asm.freg :=
  [.XMM0, .XMM1, .XMM2, .XMM3, .XMM4, .XMM5, .XMM6, .XMM7]

private def saveArgumentSources : List AbiArgument → Nat → Int → String
  | [], _, _ => ""
  | arg :: rest, index, base =>
      let save := match arg.source with
        | .int source => line s!"movq\t{ireg64 source}, {base + 8 * index}(%rsp)"
        | .float source =>
            if arg.ty = .Xsingle then
              line s!"movss\t{X86AsmPrintFloatFragment.freg source}, {base + 8 * index}(%rsp)"
            else
              line s!"movsd\t{X86AsmPrintFloatFragment.freg source}, {base + 8 * index}(%rsp)"
      save ++ saveArgumentSources rest (index + 1) base

private def placeArguments : List AbiArgument → Nat → Nat → Nat → Nat →
    Int → String
  | [], _, _, _, _, _ => ""
  | arg :: rest, argumentIndex, integerIndex, floatIndex, stackIndex, temporaryBase =>
      match arg.source with
      | .int _ =>
          match Coqlib.list_nth_z integerParamRegs (Int.ofNat integerIndex) with
          | some destination =>
              line s!"movq\t{temporaryBase + 8 * argumentIndex}(%rsp), {ireg64 destination}" ++
                placeArguments rest (argumentIndex + 1) (integerIndex + 1) floatIndex
                  stackIndex temporaryBase
          | none =>
              line s!"movq\t{temporaryBase + 8 * argumentIndex}(%rsp), %r11" ++
                line s!"movq\t%r11, {8 * stackIndex}(%rsp)" ++
                placeArguments rest (argumentIndex + 1) integerIndex floatIndex
                  (stackIndex + 1) temporaryBase
      | .float _ =>
          match Coqlib.list_nth_z floatParamRegs (Int.ofNat floatIndex) with
          | some destination =>
              let move := if arg.ty = AST.xtype.Xsingle then "movss" else "movsd"
              line s!"{move}\t{temporaryBase + 8 * argumentIndex}(%rsp), {X86AsmPrintFloatFragment.freg destination}" ++
                placeArguments rest (argumentIndex + 1) integerIndex (floatIndex + 1)
                  stackIndex temporaryBase
          | none =>
              let load := if arg.ty = AST.xtype.Xsingle then
                line s!"movl\t{temporaryBase + 8 * argumentIndex}(%rsp), %r11d"
              else line s!"movq\t{temporaryBase + 8 * argumentIndex}(%rsp), %r11"
              let store := if arg.ty = AST.xtype.Xsingle then
                line s!"movl\t%r11d, {8 * stackIndex}(%rsp)"
              else line s!"movq\t%r11, {8 * stackIndex}(%rsp)"
              load ++ store ++ placeArguments rest (argumentIndex + 1) integerIndex
                floatIndex (stackIndex + 1) temporaryBase

private def countStackArguments : List AbiArgument → Nat → Nat → Nat
  | [], _, _ => 0
  | arg :: rest, integerIndex, floatIndex =>
      match arg.source with
      | .int _ =>
          let spilled := if integerIndex < integerParamRegs.length then 0 else 1
          spilled + countStackArguments rest (integerIndex + 1) floatIndex
      | .float _ =>
          let spilled := if floatIndex < floatParamRegs.length then 0 else 1
          spilled + countStackArguments rest integerIndex (floatIndex + 1)

private def countFloatRegisterArguments : List AbiArgument → Nat → Nat
  | [], _ => 0
  | arg :: rest, floatIndex =>
      match arg.source with
      | .int _ => countFloatRegisterArguments rest floatIndex
      | .float _ =>
          (if floatIndex < floatParamRegs.length then 1 else 0) +
            countFloatRegisterArguments rest (floatIndex + 1)

private def usesRsp : List AbiArgument → Bool
  | [] => false
  | ⟨_, .int reg⟩ :: rest => (reg == Asm.ireg.RSP) || usesRsp rest
  | ⟨_, .float _⟩ :: rest => usesRsp rest

/-- Caller-saved registers of the System V ABI. The Asm semantics of `Pbuiltin
    (EF_external ..)` preserves every register but the result (`destroyedByBuiltin` is empty for
    `EF_external`), so the bridge saves and restores them around the real call. -/
private def callerSavedIregs : List Asm.ireg :=
  [.RAX, .RCX, .RDX, .RSI, .RDI, .R8, .R9, .R10, .R11]

private def allFregs : List Asm.freg :=
  [.XMM0, .XMM1, .XMM2, .XMM3, .XMM4, .XMM5, .XMM6, .XMM7,
   .XMM8, .XMM9, .XMM10, .XMM11, .XMM12, .XMM13, .XMM14, .XMM15]

private def saveSlots (regs : List AbiSource) (base : Int) (restore : Bool) : String :=
  String.join <| (regs.zipIdx).map fun (reg, index) =>
    let slot := s!"{base + 8 * index}(%rsp)"
    match reg, restore with
    | .int r, false => line s!"movq\t{ireg64 r}, {slot}"
    | .int r, true => line s!"movq\t{slot}, {ireg64 r}"
    | .float r, false => line s!"movsd\t{X86AsmPrintFloatFragment.freg r}, {slot}"
    | .float r, true => line s!"movsd\t{slot}, {X86AsmPrintFloatFragment.freg r}"

private def externalVariadicCall (name : String) (sig : AST.signature)
    (args : List (AST.builtin_arg Asm.preg)) (result : AST.builtin_res Asm.preg) : Except String String := do
  unless sig.sig_cc.cc_vararg.isSome do
    throw "only variadic external builtins are supported by the extended ABI bridge"
  let arguments ← match builtinArgs args sig.sig_args with
    | some arguments => pure arguments
    | none => throw "argument shape/type outside the extended variadic ABI bridge"
  if usesRsp arguments then
    throw "RSP source is outside the extended variadic ABI bridge"
  let stackCount := countStackArguments arguments 0 0
  let outgoingSize : Int := 8 * stackCount
  let temporaryBase := outgoingSize
  -- The result register, if any, is the only register the builtin may change.
  let (resultMove, preserved) ← match result with
    | .BR_none => pure ("", fun (_ : AbiSource) => true)
    | .BR (.IR destination) =>
        let keep := fun (reg : AbiSource) => match reg with
          | .int r => r != destination | .float _ => true
        if destination == Asm.ireg.RAX then pure ("", keep) else
        match sig.sig_res with
        | .Xbool | .Xint8signed | .Xint8unsigned | .Xint16signed | .Xint16unsigned
        | .Xint | .Xany32 => pure (line s!"movl\t%eax, {ireg32 destination}", keep)
        | .Xlong | .Xptr | .Xany64 => pure (line s!"movq\t%rax, {ireg64 destination}", keep)
        | .Xfloat | .Xsingle | .Xvoid =>
            throw "non-integer result in extended variadic ABI bridge"
    | .BR (.FR destination) =>
        let keep := fun (reg : AbiSource) => match reg with
          | .float r => r != destination | .int _ => true
        if !(sig.sig_res = AST.xtype.Xfloat || sig.sig_res = AST.xtype.Xsingle) then
          throw "non-floating result in floating result location"
        else if destination == Asm.freg.XMM0 then pure ("", keep)
        else pure (line s!"movapd\t%xmm0, {X86AsmPrintFloatFragment.freg destination}", keep)
    | _ => throw "result location outside the extended variadic ABI bridge"
  let saved := (callerSavedIregs.map AbiSource.int ++ allFregs.map AbiSource.float).filter preserved
  let saveBase := temporaryBase + 8 * arguments.length
  let callAreaSize := align (saveBase + 8 * saved.length) 16
  let floatCount := countFloatRegisterArguments arguments 0
  return line s!"subq\t${callAreaSize}, %rsp" ++
    saveSlots saved saveBase false ++
    saveArgumentSources arguments 0 temporaryBase ++
    placeArguments arguments 0 0 0 0 temporaryBase ++
    line s!"movl\t${floatCount}, %eax" ++ line s!"call\t{name}@PLT" ++ resultMove ++
    saveSlots saved saveBase true ++
    line s!"addq\t${callAreaSize}, %rsp"

private def instruction (p : Asm.program) (functionId : AST.ident) :
    Asm.instruction → Except String String
  | .Pallocframe size _ linkOfs =>
      let adjustment := stackAdjustment size
      let fullSize := adjustment + 8
      pure <| line s!"subq\t${adjustment}, %rsp" ++
        line s!".cfi_adjust_cfa_offset\t{adjustment}" ++
        line s!"leaq\t{fullSize}(%rsp), %rax" ++
        line s!"movq\t%rax, {Ptrofs.unsigned linkOfs}(%rsp)"
  | .Pfreeframe size _ _ =>
      pure <| line s!"addq\t${stackAdjustment size}, %rsp"
  | .Plabel label => pure s!"{localLabel functionId label}:\n"
  | .Pmov_rr destination source =>
      pure <| line s!"movq\t{ireg64 source}, {ireg64 destination}"
  | .Pmovl_ri destination value =>
      pure <| line s!"movl\t${Wrd.signed value}, {ireg32 destination}"
  | .Pmovq_ri destination value =>
      pure <| line s!"movabsq\t${Wrd.signed value}, {ireg64 destination}"
  | .Pmov_rs destination id =>
      pure <| line s!"leaq\t{symbol p id}(%rip), {ireg64 destination}"
  | .Pmovl_rm destination addr => do
      pure <| line s!"movl\t{← addressWith p ireg64 addr}, {ireg32 destination}"
  | .Pmovq_rm destination addr => do
      pure <| line s!"movq\t{← addressWith p ireg64 addr}, {ireg64 destination}"
  | .Pmovl_mr addr source => do
      pure <| line s!"movl\t{ireg32 source}, {← addressWith p ireg64 addr}"
  | .Pmovq_mr addr source => do
      pure <| line s!"movq\t{ireg64 source}, {← addressWith p ireg64 addr}"
  | .Pmov_rm_a destination addr => do
      pure <| line s!"movq\t{← addressWith p ireg64 addr}, {ireg64 destination}"
  | .Pmov_mr_a addr source => do
      pure <| line s!"movq\t{ireg64 source}, {← addressWith p ireg64 addr}"
  | .Pmovb_mr addr source => do
      pure <| line s!"movb\t{ireg8 source}, {← addressWith p ireg64 addr}"
  | .Pmovw_mr addr source => do
      pure <| line s!"movw\t{ireg16 source}, {← addressWith p ireg64 addr}"
  | .Pmovzb_rr destination source =>
      pure <| line s!"movzbl\t{ireg8 source}, {ireg32 destination}"
  | .Pmovzb_rm destination addr => do
      pure <| line s!"movzbl\t{← addressWith p ireg64 addr}, {ireg32 destination}"
  | .Pmovsb_rr destination source =>
      pure <| line s!"movsbl\t{ireg8 source}, {ireg32 destination}"
  | .Pmovsb_rm destination addr => do
      pure <| line s!"movsbl\t{← addressWith p ireg64 addr}, {ireg32 destination}"
  | .Pmovzw_rr destination source =>
      pure <| line s!"movzwl\t{ireg16 source}, {ireg32 destination}"
  | .Pmovzw_rm destination addr => do
      pure <| line s!"movzwl\t{← addressWith p ireg64 addr}, {ireg32 destination}"
  | .Pmovsw_rr destination source =>
      pure <| line s!"movswl\t{ireg16 source}, {ireg32 destination}"
  | .Pmovsw_rm destination addr => do
      pure <| line s!"movswl\t{← addressWith p ireg64 addr}, {ireg32 destination}"
  | .Pmovzl_rr destination source =>
      pure <| line s!"movl\t{ireg32 source}, {ireg32 destination}"
  | .Pmovsl_rr destination source =>
      pure <| line s!"movslq\t{ireg32 source}, {ireg64 destination}"
  | .Pmovls_rr _ => pure ""
  | .Pleal destination addr => do
      pure <| line s!"leal\t{← addressWith p ireg32 addr}, {ireg32 destination}"
  | .Pleaq destination addr => do
      pure <| line s!"leaq\t{← addressWith p ireg64 addr}, {ireg64 destination}"
  | .Pnegl destination => pure <| line s!"negl\t{ireg32 destination}"
  | .Pnegq destination => pure <| line s!"negq\t{ireg64 destination}"
  | .Paddl_ri destination value =>
      pure <| line s!"addl\t${Wrd.signed value}, {ireg32 destination}"
  | .Paddq_ri destination value =>
      pure <| line s!"addq\t${Wrd.signed value}, {ireg64 destination}"
  | .Psubl_rr destination source =>
      pure <| line s!"subl\t{ireg32 source}, {ireg32 destination}"
  | .Psubq_rr destination source =>
      pure <| line s!"subq\t{ireg64 source}, {ireg64 destination}"
  | .Pimull_rr destination source =>
      pure <| line s!"imull\t{ireg32 source}, {ireg32 destination}"
  | .Pimulq_rr destination source =>
      pure <| line s!"imulq\t{ireg64 source}, {ireg64 destination}"
  | .Pimull_ri destination value =>
      pure <| line s!"imull\t${Wrd.signed value}, {ireg32 destination}"
  | .Pimulq_ri destination value =>
      pure <| line s!"imulq\t${Wrd.signed value}, {ireg64 destination}"
  | .Pcltd => pure <| line "cltd"
  | .Pcqto => pure <| line "cqto"
  | .Pdivl source => pure <| line s!"divl\t{ireg32 source}"
  | .Pdivq source => pure <| line s!"divq\t{ireg64 source}"
  | .Pidivl source => pure <| line s!"idivl\t{ireg32 source}"
  | .Pidivq source => pure <| line s!"idivq\t{ireg64 source}"
  | .Pandl_rr destination source =>
      pure <| line s!"andl\t{ireg32 source}, {ireg32 destination}"
  | .Pandq_rr destination source =>
      pure <| line s!"andq\t{ireg64 source}, {ireg64 destination}"
  | .Pandl_ri destination value =>
      pure <| line s!"andl\t${Wrd.signed value}, {ireg32 destination}"
  | .Pandq_ri destination value =>
      pure <| line s!"andq\t${Wrd.signed value}, {ireg64 destination}"
  | .Porl_rr destination source =>
      pure <| line s!"orl\t{ireg32 source}, {ireg32 destination}"
  | .Porq_rr destination source =>
      pure <| line s!"orq\t{ireg64 source}, {ireg64 destination}"
  | .Porl_ri destination value =>
      pure <| line s!"orl\t${Wrd.signed value}, {ireg32 destination}"
  | .Porq_ri destination value =>
      pure <| line s!"orq\t${Wrd.signed value}, {ireg64 destination}"
  | .Pxorl_r destination =>
      pure <| line s!"xorl\t{ireg32 destination}, {ireg32 destination}"
  | .Pxorq_r destination =>
      pure <| line s!"xorq\t{ireg64 destination}, {ireg64 destination}"
  | .Pxorl_rr destination source =>
      pure <| line s!"xorl\t{ireg32 source}, {ireg32 destination}"
  | .Pxorq_rr destination source =>
      pure <| line s!"xorq\t{ireg64 source}, {ireg64 destination}"
  | .Pnotl destination => pure <| line s!"notl\t{ireg32 destination}"
  | .Pnotq destination => pure <| line s!"notq\t{ireg64 destination}"
  | .Psall_rcl destination => pure <| line s!"sall\t%cl, {ireg32 destination}"
  | .Psalq_rcl destination => pure <| line s!"salq\t%cl, {ireg64 destination}"
  | .Pshrl_rcl destination => pure <| line s!"shrl\t%cl, {ireg32 destination}"
  | .Pshrq_rcl destination => pure <| line s!"shrq\t%cl, {ireg64 destination}"
  | .Psarl_rcl destination => pure <| line s!"sarl\t%cl, {ireg32 destination}"
  | .Psarq_rcl destination => pure <| line s!"sarq\t%cl, {ireg64 destination}"
  | .Psall_ri destination value =>
      pure <| line s!"sall\t${Wrd.unsigned value}, {ireg32 destination}"
  | .Psalq_ri destination value =>
      pure <| line s!"salq\t${Wrd.unsigned value}, {ireg64 destination}"
  | .Pshrl_ri destination value =>
      pure <| line s!"shrl\t${Wrd.unsigned value}, {ireg32 destination}"
  | .Pshrq_ri destination value =>
      pure <| line s!"shrq\t${Wrd.unsigned value}, {ireg64 destination}"
  | .Psarl_ri destination value =>
      pure <| line s!"sarl\t${Wrd.unsigned value}, {ireg32 destination}"
  | .Psarq_ri destination value =>
      pure <| line s!"sarq\t${Wrd.unsigned value}, {ireg64 destination}"
  | .Prorl_ri destination value =>
      pure <| line s!"rorl\t${Wrd.unsigned value}, {ireg32 destination}"
  | .Prorq_ri destination value =>
      pure <| line s!"rorq\t${Wrd.unsigned value}, {ireg64 destination}"
  | .Pcmpl_rr left right => pure <| line s!"cmpl\t{ireg32 right}, {ireg32 left}"
  | .Pcmpq_rr left right => pure <| line s!"cmpq\t{ireg64 right}, {ireg64 left}"
  | .Pcmpl_ri left value => pure <| line s!"cmpl\t${Wrd.signed value}, {ireg32 left}"
  | .Pcmpq_ri left value => pure <| line s!"cmpq\t${Wrd.signed value}, {ireg64 left}"
  | .Ptestl_rr left right => pure <| line s!"testl\t{ireg32 right}, {ireg32 left}"
  | .Ptestq_rr left right => pure <| line s!"testq\t{ireg64 right}, {ireg64 left}"
  | .Ptestl_ri left value => pure <| line s!"testl\t${Wrd.signed value}, {ireg32 left}"
  | .Ptestq_ri left value => pure <| line s!"testq\t${Wrd.signed value}, {ireg64 left}"
  | .Pcmov cond destination source =>
      pure <| line s!"cmov{condition cond}\t{ireg64 source}, {ireg64 destination}"
  | .Psetcc cond destination => pure <|
      line s!"set{condition cond}\t{ireg8 destination}" ++
      line s!"movzbl\t{ireg8 destination}, {ireg32 destination}"
  | .Pjmp_l label => pure <| line s!"jmp\t{localLabel functionId label}"
  | .Pjmp_s id _ => pure <| line s!"jmp\t{symbol p id}"
  | .Pjmp_r reg _ => pure <| line s!"jmp\t*{ireg64 reg}"
  | .Pjcc cond label => pure <| line s!"j{condition cond}\t{localLabel functionId label}"
  | .Pjcc2 first second label => pure <|
      line s!"j{negCondition first}\t1f" ++
      line s!"j{condition second}\t{localLabel functionId label}" ++
      "1:\n"
  | .Pcall_s id _ => pure <| line s!"call\t{symbol p id}"
  | .Pcall_r reg _ => pure <| line s!"call\t*{ireg64 reg}"
  | .Pbuiltin (.EF_external name sig) args result =>
      externalVariadicCall name sig args result
  | .Pret => pure <| line "ret"
  | .Paddl_mi _ _ => throw "unsupported instruction Paddl_mi"
  | .Pbsfl _ _ => throw "unsupported instruction Pbsfl"
  | .Pbsrl _ _ => throw "unsupported instruction Pbsrl"
  | .Pbswap64 _ => throw "unsupported instruction Pbswap64"
  | .Pcfi_adjust _ => throw "unsupported instruction Pcfi_adjust"
  | .Pfldl_m _ => throw "unsupported instruction Pfldl_m"
  | .Pflds_m _ => throw "unsupported instruction Pflds_m"
  | .Pfstpl_m _ => throw "unsupported instruction Pfstpl_m"
  | .Pfstps_m _ => throw "unsupported instruction Pfstps_m"
  | .Pimull_r _ => throw "unsupported instruction Pimull_r"
  | .Pjmptbl _ _ => throw "unsupported instruction Pjmptbl"
  | .Pmovb_rm _ _ => throw "unsupported instruction Pmovb_rm"
  | .Pmovq_rf _ _ => throw "unsupported instruction Pmovq_rf"
  | .Pmovsq_mr _ _ => throw "unsupported instruction Pmovsq_mr"
  | .Pmovsq_rm _ _ => throw "unsupported instruction Pmovsq_rm"
  | .Pmovsb => throw "unsupported instruction Pmovsb"
  | .Pmovsw => throw "unsupported instruction Pmovsw"
  | .Pmovw_rm _ _ => throw "unsupported instruction Pmovw_rm"
  | .Pmull_r _ => throw "unsupported instruction Pmull_r"
  | .Pnegd _ => throw "unsupported instruction Pnegd"
  | .Pnegs _ => throw "unsupported instruction Pnegs"
  | .Psbbl_rr _ _ => throw "unsupported instruction Psbbl_rr"
  | .Pshld_ri _ _ _ => throw "unsupported instruction Pshld_ri"
  | .Psubl_ri _ _ => throw "unsupported instruction Psubl_ri"
  | .Pxorl_ri _ _ => throw "unsupported instruction Pxorl_ri"
  | other => do
      match ← X86AsmPrintFloatFragment.printInstruction (addressWith p ireg64) other with
      | some text => pure text
      | none => throw "instruction outside the extended fail-closed native smoke fragment"

private def code (p : Asm.program) (functionId : AST.ident)
    (instructions : Asm.code) : Except String String := do
  return String.join (← instructions.mapM (instruction p functionId))

private def internalFunction (p : Asm.program) (id : AST.ident)
    (fn : Asm.function) : Except String String := do
  let name := symbol p id
  let body ← code p id fn.fn_code
  let visibility := if id ∈ p.prog_public then line s!".globl\t{name}" else ""
  return line ".text" ++ line ".align\t16" ++ visibility ++
    s!"{name}:\n" ++ line ".cfi_startproc" ++ body ++
    line ".cfi_endproc" ++ line s!".type\t{name}, @function" ++
    line s!".size\t{name}, . - {name}" ++ "\n"

private def initData (p : Asm.program) : AST.init_data → Except String String
  | .Init_int8 value => pure <| line s!".byte\t{Wrd.unsigned value}"
  | .Init_int16 value => pure <| line s!".short\t{Wrd.unsigned value}"
  | .Init_int32 value => pure <| line s!".long\t{Wrd.unsigned value}"
  | .Init_int64 value => pure <| line s!".quad\t{Wrd.unsigned value}"
  | .Init_float32 value => pure <| line s!".long\t{Wrd.unsigned (Float32.to_bits value)}"
  | .Init_float64 value => pure <| line s!".quad\t{Wrd.unsigned (Float.to_bits value)}"
  | .Init_space size => pure <| line s!".zero\t{max size 0}"
  | .Init_addrof id offset =>
      pure <| line s!".quad\t{symbol p id}{signedOffset (Ptrofs.signed offset)}"

private def globalDefinition (p : Asm.program) :
    AST.ident × AST.globdef Asm.fundef Unit → Except String String
  | (id, .Gfun (.Internal fn)) => internalFunction p id fn
  | (_, .Gfun (.External _)) => pure ""
  | (id, .Gvar var) => do
      let bytes ← var.gvar_init.mapM (initData p)
      let name := symbol p id
      let sectionName := if var.gvar_readonly then ".section\t.rodata" else ".data"
      let visibility := if id ∈ p.prog_public then line s!".globl\t{name}" else ""
      return line sectionName ++ line ".align\t8" ++ visibility ++ s!"{name}:\n" ++
        String.join bytes ++ line s!".type\t{name}, @object" ++
        line s!".size\t{name}, . - {name}" ++ "\n"

/-- Print exactly the extended native-test fragment, rejecting everything else. -/
def program (p : Asm.program) : Except String String := do
  let definitions ← p.prog_defs.mapM (globalDefinition p)
  return "# Generated from CompCertLean Asm (extended native differential smoke test)\n" ++
    String.join definitions ++ line ".section .note.GNU-stack,\"\",@progbits"

end CompCert.X86AsmPrintExtended
