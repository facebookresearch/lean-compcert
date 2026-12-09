import CompCert.lean.exec.Load

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: it is an
s-expression codec between the port's syntax trees and the canonical exports of CompCert's OCaml
tools (`tools/ExportSexp*.ml`), used by the drivers `interp`/`x86c` and the differential tests.
CompCert needs no such bridge (its OCaml code works on the extracted trees). Untrusted, outside the
theorem. -/

/-!
# Re-encoding a program as an s-expression

The exact inverse of `CompCert/lean/exec/Load.lean`, and therefore the mirror of
`tools/ExportSexp.ml`.  Its purpose is the round-trip check

    parse  :  text        -> Sexp
    decode :  Sexp        -> CsyntaxProgram        (Load)
    encode :  CsyntaxProgram -> Sexp               (this file)

with `encode (decode e) = e` required to hold.  That is a real test of the
loader over arbitrary C: if the decoder silently drops a field, or normalises a
value it should not, the re-encoded tree differs.

Machine integers are printed as their unsigned representative and floats as
their IEEE bit pattern, exactly as the OCaml exporter does, so the two trees are
comparable verbatim.
-/

namespace CompCert
namespace Dump

open Sexp

/-! ## Building blocks -/

@[inline] def a (s : String) : Sexp := .atom s
@[inline] def node (tag : String) (xs : List Sexp) : Sexp :=
  .node (#[Sexp.atom tag] ++ xs.toArray)
@[inline] def lst (xs : List Sexp) : Sexp := .node xs.toArray
@[inline] def zi (i : Int) : Sexp := .atom (toString i)
@[inline] def nat (n : Nat) : Sexp := .atom (toString n)
@[inline] def bl (b : Bool) : Sexp := .atom (if b then "t" else "f")
@[inline] def pos (p : positive) : Sexp := .atom (toString p)

def opt {α : Type} (f : α → Sexp) : Option α → Sexp
  | none => a "none"
  | some x => node "some" [f x]

/-! ## Leaves -/

def intsize : Ctypes.intsize → Sexp
  | .I8 => a "I8" | .I16 => a "I16" | .I32 => a "I32" | .IBool => a "IBool"

def signedness : Ctypes.signedness → Sexp
  | .Signed => a "signed" | .Unsigned => a "unsigned"

def floatsize : Ctypes.floatsize → Sexp
  | .F32 => a "F32" | .F64 => a "F64"

def attr (x : Ctypes.attr) : Sexp := node "attr" [bl x.attr_volatile, opt nat x.attr_alignas]

def callconv (cc : AST.calling_convention) : Sexp :=
  node "cc" [opt zi cc.cc_vararg, bl cc.cc_unproto, bl cc.cc_structret]

def typ : AST.typ → Sexp
  | .Tint => a "tint" | .Tfloat => a "tfloat" | .Tlong => a "tlong"
  | .Tsingle => a "tsingle" | .Tany32 => a "tany32" | .Tany64 => a "tany64"

def xtype : AST.xtype → Sexp
  | .Xbool => a "xbool"
  | .Xint8signed => a "xint8s" | .Xint8unsigned => a "xint8u"
  | .Xint16signed => a "xint16s" | .Xint16unsigned => a "xint16u"
  | .Xint => a "xint" | .Xfloat => a "xfloat" | .Xlong => a "xlong"
  | .Xsingle => a "xsingle" | .Xptr => a "xptr"
  | .Xany32 => a "xany32" | .Xany64 => a "xany64" | .Xvoid => a "xvoid"

def chunk : AST.memory_chunk → Sexp
  | .Mbool => a "mbool"
  | .Mint8signed => a "mint8s" | .Mint8unsigned => a "mint8u"
  | .Mint16signed => a "mint16s" | .Mint16unsigned => a "mint16u"
  | .Mint32 => a "mint32" | .Mint64 => a "mint64"
  | .Mfloat32 => a "mfloat32" | .Mfloat64 => a "mfloat64"
  | .Many32 => a "many32" | .Many64 => a "many64"

def signature (sg : AST.signature) : Sexp :=
  node "sig" [lst (sg.sig_args.map xtype), xtype sg.sig_res, callconv sg.sig_cc]

/-! ## Types -/

partial def ctype : Ctypes.type → Sexp
  | .Tvoid => a "void"
  | .Tint sz sg at_ => node "int" [intsize sz, signedness sg, attr at_]
  | .Tlong sg at_ => node "long" [signedness sg, attr at_]
  | .Tfloat sz at_ => node "float" [floatsize sz, attr at_]
  | .Tpointer t at_ => node "ptr" [ctype t, attr at_]
  | .Tarray t n at_ => node "array" [ctype t, zi n, attr at_]
  | .Tfunction args res cc => node "fun" [lst (args.map ctype), ctype res, callconv cc]
  | .Tstruct id at_ => node "struct" [pos id, attr at_]
  | .Tunion id at_ => node "union" [pos id, attr at_]

def member : Ctypes.member → Sexp
  | .Member_plain id t => node "plain" [pos id, ctype t]
  | .Member_bitfield id sz sg at_ w pad =>
      node "bitfield" [pos id, intsize sz, signedness sg, attr at_, zi w, bl pad]

def composite : Ctypes.composite_definition → Sexp
  | .Composite id su ms at_ =>
      node "composite" [pos id, a (match su with | .Struct => "struct" | .Union => "union"),
                        lst (ms.map member), attr at_]

/-! ## External functions -/

def extFun : AST.external_function → Sexp
  | .EF_external n sg => node "ef_external" [.str n, signature sg]
  | .EF_builtin n sg => node "ef_builtin" [.str n, signature sg]
  | .EF_runtime n sg => node "ef_runtime" [.str n, signature sg]
  | .EF_vload c => node "ef_vload" [chunk c]
  | .EF_vstore c => node "ef_vstore" [chunk c]
  | .EF_malloc => a "ef_malloc"
  | .EF_free => a "ef_free"
  | .EF_memcpy sz al => node "ef_memcpy" [zi sz, zi al]
  | .EF_annot k t tys => node "ef_annot" [pos k, .str t, lst (tys.map typ)]
  | .EF_annot_val k t ty => node "ef_annot_val" [pos k, .str t, typ ty]
  | .EF_inline_asm t sg clob =>
      node "ef_inline_asm" [.str t, signature sg, lst (clob.map Sexp.str)]
  | .EF_debug k t tys => node "ef_debug" [pos k, pos t, lst (tys.map typ)]

/-! ## Values and expressions -/

def value : Values.val → Sexp
  | .Vundef => a "vundef"
  | .Vint n => node "vint" [zi (Wrd.unsigned n)]
  | .Vlong n => node "vlong" [zi (Wrd.unsigned n)]
  | .Vfloat f => node "vfloat" [zi (Wrd.unsigned (Float.to_bits f))]
  | .Vsingle f => node "vsingle" [zi (Wrd.unsigned (Float32.to_bits f))]
  | .Vptr b o => node "vptr" [pos b, zi (Ptrofs.unsigned o)]

def unop : Cop.unary_operation → Sexp
  | .Onotbool => a "notbool" | .Onotint => a "notint"
  | .Oneg => a "neg" | .Oabsfloat => a "absfloat"

def binop : Cop.binary_operation → Sexp
  | .Oadd => a "add" | .Osub => a "sub" | .Omul => a "mul" | .Odiv => a "div"
  | .Omod => a "mod" | .Oand => a "and" | .Oor => a "or" | .Oxor => a "xor"
  | .Oshl => a "shl" | .Oshr => a "shr" | .Oeq => a "eq" | .One => a "ne"
  | .Olt => a "lt" | .Ogt => a "gt" | .Ole => a "le" | .Oge => a "ge"

def bitfield : Ctypes.bitfield → Sexp
  | .Full => a "full"
  | .Bits sz sg p w => node "bits" [intsize sz, signedness sg, zi p, zi w]

mutual

partial def expr : Csyntax.expr → Sexp
  | .Eval v t => node "val" [value v, ctype t]
  | .Evar x t => node "var" [pos x, ctype t]
  | .Efield l f t => node "field" [expr l, pos f, ctype t]
  | .Evalof l t => node "valof" [expr l, ctype t]
  | .Ederef r t => node "deref" [expr r, ctype t]
  | .Eaddrof l t => node "addrof" [expr l, ctype t]
  | .Eunop o r t => node "unop" [unop o, expr r, ctype t]
  | .Ebinop o r1 r2 t => node "binop" [binop o, expr r1, expr r2, ctype t]
  | .Ecast r t => node "cast" [expr r, ctype t]
  | .Eseqand r1 r2 t => node "seqand" [expr r1, expr r2, ctype t]
  | .Eseqor r1 r2 t => node "seqor" [expr r1, expr r2, ctype t]
  | .Econdition r1 r2 r3 t => node "cond" [expr r1, expr r2, expr r3, ctype t]
  | .Esizeof t1 t => node "sizeof" [ctype t1, ctype t]
  | .Ealignof t1 t => node "alignof" [ctype t1, ctype t]
  | .Eassign l r t => node "assign" [expr l, expr r, ctype t]
  | .Eassignop o l r tres t => node "assignop" [binop o, expr l, expr r, ctype tres, ctype t]
  | .Epostincr d l t =>
      node "postincr" [a (match d with | .Incr => "incr" | .Decr => "decr"), expr l, ctype t]
  | .Ecomma r1 r2 t => node "comma" [expr r1, expr r2, ctype t]
  | .Ecall r1 args t => node "call" [expr r1, exprlist args, ctype t]
  | .Ebuiltin ef tys args t =>
      node "builtin" [extFun ef, lst (tys.map ctype), exprlist args, ctype t]
  | .Eloc b o bf t => node "loc" [pos b, zi (Ptrofs.unsigned o), bitfield bf, ctype t]
  | .Eparen r tc t => node "paren" [expr r, ctype tc, ctype t]

partial def exprlist (el : Csyntax.exprlist) : Sexp :=
  let rec elems : Csyntax.exprlist → List Sexp
    | .Enil => []
    | .Econs e l => expr e :: elems l
  lst (elems el)

end

/-! ## Statements -/

mutual

partial def stmt : Csyntax.statement → Sexp
  | .Sskip => a "skip"
  | .Sdo e => node "do" [expr e]
  | .Ssequence s1 s2 => node "seq" [stmt s1, stmt s2]
  | .Sifthenelse e s1 s2 => node "if" [expr e, stmt s1, stmt s2]
  | .Swhile e s => node "while" [expr e, stmt s]
  | .Sdowhile e s => node "dowhile" [expr e, stmt s]
  | .Sfor s1 e s2 s3 => node "for" [stmt s1, expr e, stmt s2, stmt s3]
  | .Sbreak => a "break"
  | .Scontinue => a "continue"
  | .Sreturn none => a "return"
  | .Sreturn (some e) => node "return" [expr e]
  | .Sswitch e ls => node "switch" [expr e, lblStmts ls]
  | .Slabel l s => node "label" [pos l, stmt s]
  | .Sgoto l => node "goto" [pos l]

partial def lblStmts (ls : Csyntax.labeled_statements) : Sexp :=
  let rec elems : Csyntax.labeled_statements → List Sexp
    | .LSnil => []
    | .LScons none s l => node "default" [stmt s] :: elems l
    | .LScons (some c) s l => node "case" [zi c, stmt s] :: elems l
  lst (elems ls)

end

/-! ## Definitions and programs -/

def initData : AST.init_data → Sexp
  | .Init_int8 n => node "i8" [zi (Wrd.unsigned n)]
  | .Init_int16 n => node "i16" [zi (Wrd.unsigned n)]
  | .Init_int32 n => node "i32" [zi (Wrd.unsigned n)]
  | .Init_int64 n => node "i64" [zi (Wrd.unsigned n)]
  | .Init_float32 f => node "f32" [zi (Wrd.unsigned (Float32.to_bits f))]
  | .Init_float64 f => node "f64" [zi (Wrd.unsigned (Float.to_bits f))]
  | .Init_space n => node "space" [zi n]
  | .Init_addrof id o => node "addrof" [pos id, zi (Ptrofs.unsigned o)]

def param (p : AST.ident × Ctypes.type) : Sexp := lst [pos p.1, ctype p.2]

def func (f : Csyntax.function) : Sexp :=
  node "fn" [ctype f.fn_return, callconv f.fn_callconv,
             lst (f.fn_params.map param), lst (f.fn_vars.map param), stmt f.fn_body]

def fundef : Csyntax.fundef → Sexp
  | .Internal f => node "internal" [func f]
  | .External ef args res cc =>
      node "external" [extFun ef, lst (args.map ctype), ctype res, callconv cc]

def globvar (v : AST.globvar Ctypes.type) : Sexp :=
  node "globvar" [ctype v.gvar_info, lst (v.gvar_init.map initData),
                  bl v.gvar_readonly, bl v.gvar_volatile]

def globdef : AST.ident × AST.globdef Csyntax.fundef Ctypes.type → Sexp
  | (id, .Gfun f) => node "gfun" [pos id, fundef f]
  | (id, .Gvar v) => node "gvar" [pos id, globvar v]

def program (lp : Load.LoadedProgram) : Sexp :=
  let p := lp.prog
  node "program"
    [ node "source" [.str lp.source]
    , node "first-unused-ident" [pos lp.firstUnusedIdent]
    , node "names" [lst (lp.names.map (fun (i, s) => lst [pos i, .str s]))]
    , node "types" [lst (p.prog_types.map composite)]
    , node "defs" [lst (p.prog_defs.map globdef)]
    , node "public" [lst (p.prog_public.map pos)]
    , node "main" [pos p.prog_main] ]

/-! ## Rendering, for comparison and diagnostics -/

/-- One-line, whitespace-free rendering.  Two `Sexp`s render to the same string
    iff they are structurally equal, so this doubles as the comparison used by
    the round-trip check -- and gives a readable diff when it fails. -/
partial def render : Sexp → String
  | .atom s => s
  | .str s =>
      let esc := s.foldl (fun acc c =>
        match c with
        | '"' => acc ++ "\\\""
        | '\\' => acc ++ "\\\\"
        | '\n' => acc ++ "\\n"
        | '\t' => acc ++ "\\t"
        | '\r' => acc ++ "\\r"
        | c => if c.toNat < 32 || c.toNat > 126 then acc ++ s!"\\x{c.toNat}" else acc.push c) ""
      "\"" ++ esc ++ "\""
  | .node l => "(" ++ " ".intercalate (l.toList.map render) ++ ")"

/-- Where two renderings first differ, with a little context on each side. -/
def firstDifference (s s' : String) : String :=
  let cs := s.toList
  let cs' := s'.toList
  let rec firstDiff : List Char → List Char → Nat → Nat
    | x :: xs, y :: ys, i => if x == y then firstDiff xs ys (i + 1) else i
    | _, _, i => i
  let i := firstDiff cs cs' 0
  let lo := if i > 60 then i - 60 else 0
  let ctx (l : List Char) : String := String.ofList ((l.drop lo).take 120)
  s!"differs at offset {i}\n  exported: …{ctx cs}…\n  reloaded: …{ctx cs'}…"

/-- The round-trip check: parse, decode, re-encode, compare. -/
def roundTrip (text : String) : Except String Unit := do
  let e ← Sexp.parse text
  let lp ← Load.decProgram e
  let e' := program lp
  let s := render e
  let s' := render e'
  if s == s' then return () else .error ("round trip " ++ firstDifference s s')

end Dump
end CompCert
