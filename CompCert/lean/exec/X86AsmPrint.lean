import CompCert.x86.Asmgen

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: a port of
CompCert's untrusted OCaml Asm expansion and printing (`x86/Asmexpand.ml`, `backend/PrintAsm.ml`,
`x86/TargetPrinter.ml`; OCaml, not Rocq files), used by `x86c`'s optional Lean printer. Outside the
theorem. -/

/-!
# Conservative GNU x86-64 assembly printer

This printer is deliberately fail-closed.  It supports the small instruction
fragment used by the native smoke corpus and reports every other constructor
instead of guessing at CompCert's assembler conventions.  Pseudo frame
instructions are expanded exactly as `x86/Asmexpand.ml` does for non-variadic
ELF64 functions.

The semantic development does not depend on this module.  It is only a native
differential-testing bridge for programs produced by Lean's `Asmgen`.
-/

namespace CompCert.X86AsmPrint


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

private def align (n alignment : Int) : Int :=
  ((n + alignment - 1) / alignment) * alignment

private def stackAdjustment (size : Int) : Int := align size 16 - 8

private def line (text : String) : String := "\t" ++ text ++ "\n"

private def symbol (p : Asm.program) (id : AST.ident) : String :=
  if id == p.prog_main then "main" else s!"__compcertlean_{id}"

private def symbolicAddress (p : Asm.program) (address : Asm.addrmode) : Except String String :=
  match address with
  | ⟨none, none, .inr (id, ofs)⟩ =>
      let displacement := Ptrofs.signed ofs
      let suffix := if displacement = 0 then "" else if displacement < 0 then
        toString displacement else "+" ++ toString displacement
      pure s!"{symbol p id}{suffix}(%rip)"
  | _ => .error "addressing mode outside the fail-closed native smoke fragment"

private def instruction (p : Asm.program) : Asm.instruction → Except String String
  | .Pallocframe size _ linkOfs =>
      let adjustment := stackAdjustment size
      let fullSize := adjustment + 8
      pure <| line s!"subq\t${adjustment}, %rsp" ++
        line s!".cfi_adjust_cfa_offset\t{adjustment}" ++
        line s!"leaq\t{fullSize}(%rsp), %rax" ++
        line s!"movq\t%rax, {Ptrofs.unsigned linkOfs}(%rsp)"
  | .Pfreeframe size _ _ =>
      pure <| line s!"addq\t${stackAdjustment size}, %rsp"
  | .Pmovl_ri destination value =>
      pure <| line s!"movl\t${Wrd.signed value}, {ireg32 destination}"
  | .Pleaq destination address => do
      pure <| line s!"leaq\t{← symbolicAddress p address}, {ireg64 destination}"
  | .Pxorl_r destination =>
      pure <| line s!"xorl\t{ireg32 destination}, {ireg32 destination}"
  | .Pcltd => pure <| line "cltd"
  | .Pidivl divisor => pure <| line s!"idivl\t{ireg32 divisor}"
  | .Psall_rcl destination => pure <| line s!"sall\t%cl, {ireg32 destination}"
  | .Pbuiltin (.EF_external name sig) [.BA (.IR source)] _ =>
      if sig.sig_args = [.Xptr] ∧ sig.sig_cc.cc_vararg.isSome then
        let move := if source == .RDI then "" else
          line s!"movq\t{ireg64 source}, %rdi"
        pure <| move ++ line "movl\t$0, %eax" ++ line s!"call\t{name}@PLT"
      else .error "external call outside the fail-closed native smoke ABI fragment"
  | .Pret => pure <| line "ret"
  | _ => .error "instruction outside the fail-closed native smoke fragment"

private def code (p : Asm.program) (instructions : Asm.code) : Except String String := do
  return String.join (← instructions.mapM (instruction p))

private def internalFunction (p : Asm.program) (id : AST.ident)
    (fn : Asm.function) : Except String String := do
  let name := symbol p id
  let body ← code p fn.fn_code
  let visibility := if id ∈ p.prog_public then line s!".globl\t{name}" else ""
  return line ".text" ++ line ".align\t16" ++ visibility ++
    s!"{name}:\n" ++ line ".cfi_startproc" ++ body ++
    line ".cfi_endproc" ++ line s!".type\t{name}, @function" ++
    line s!".size\t{name}, . - {name}" ++ "\n"

private def globalDefinition (p : Asm.program) :
    AST.ident × AST.globdef Asm.fundef Unit → Except String String
  | (id, .Gfun (.Internal fn)) => internalFunction p id fn
  | (_, .Gfun (.External _)) => pure ""
  | (id, .Gvar var) => do
      let bytes ← var.gvar_init.mapM fun datum => match datum with
        | .Init_int8 value => pure <| line s!".byte\t{Wrd.unsigned value}"
        | .Init_space size => pure <| line s!".zero\t{max size 0}"
        | _ => .error "global initializer outside the fail-closed native smoke fragment"
      let name := symbol p id
      let sectionName := if var.gvar_readonly then ".section\t.rodata" else ".data"
      return line sectionName ++ line ".align\t1" ++ s!"{name}:\n" ++
        String.join bytes ++ line s!".type\t{name}, @object" ++
        line s!".size\t{name}, . - {name}" ++ "\n"

/-- Print the supported `Asmgen` output as GNU/ELF x86-64 assembly. -/
def program (p : Asm.program) : Except String String := do
  let definitions ← p.prog_defs.mapM (globalDefinition p)
  return "# Generated from CompCertLean Asm (native differential smoke test)\n" ++
    String.join definitions ++ line ".section .note.GNU-stack,\"\",@progbits"

end CompCert.X86AsmPrint
