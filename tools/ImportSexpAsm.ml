(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Import of the canonical x86-64 Asm s-expression (the inverse of
   ExportSexpAsm.ml / CompCert.lean.exec.AsmDump) into CompCert 3.17's own
   `Asm.program`.

   Untrusted, like the exporters.  Fail-closed: an unknown tag, a wrong arity
   or a malformed number raises `Error`.  The caller (Asm2sDriver.ml) also
   re-exports the imported program with ExportSexpAsm and requires the result
   to be structurally equal to the input (`roundtrip_check`), so a program is
   accepted only if CompCert's exporter prints it back as the very
   s-expression that was read.  Keep in lockstep with ExportSexpAsm.ml. *)
[@@@warning "-45"]
open AST
open Asm

exception Error of string
let fail fmt = Printf.ksprintf (fun s -> raise (Error s)) fmt

(* ------------------------------------------------------------------ *)
(* S-expressions                                                       *)

type sexp = Atom of string | Str of string | Node of sexp list

let parse_string (s : string) : sexp =
  let n = String.length s in
  let i = ref 0 in
  let is_space c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
  let rec skip () = if !i < n && is_space s.[!i] then (incr i; skip ()) in
  let hex c = match c with
    | '0'..'9' -> Char.code c - 48
    | 'a'..'f' -> Char.code c - 87
    | 'A'..'F' -> Char.code c - 55
    | _ -> fail "bad \\x escape" in
  let rec one () =
    skip ();
    if !i >= n then fail "unexpected end of input";
    match s.[!i] with
    | '(' -> incr i; Node (many [])
    | ')' -> fail "unexpected ')' at offset %d" !i
    | '"' ->
        incr i;
        let b = Buffer.create 16 in
        let rec loop () =
          if !i >= n then fail "unterminated string";
          let c = s.[!i] in
          incr i;
          if c = '"' then ()
          else if c = '\\' then begin
            if !i >= n then fail "unterminated escape";
            let e = s.[!i] in
            incr i;
            (match e with
             | 'n' -> Buffer.add_char b '\n'
             | 't' -> Buffer.add_char b '\t'
             | 'r' -> Buffer.add_char b '\r'
             | '"' | '\\' -> Buffer.add_char b e
             | 'x' ->
                 if !i + 1 >= n then fail "unterminated \\x escape";
                 Buffer.add_char b (Char.chr (hex s.[!i] * 16 + hex s.[!i + 1]));
                 i := !i + 2
             | _ -> fail "unknown escape \\%c" e);
            loop ()
          end else (Buffer.add_char b c; loop ()) in
        loop ();
        Str (Buffer.contents b)
    | _ ->
        let j = !i in
        while !i < n && not (is_space s.[!i]) && s.[!i] <> '(' && s.[!i] <> ')' && s.[!i] <> '"' do
          incr i
        done;
        Atom (String.sub s j (!i - j))
  and many acc =
    skip ();
    if !i >= n then fail "unterminated '('";
    if s.[!i] = ')' then (incr i; List.rev acc) else many (one () :: acc) in
  let e = one () in
  skip ();
  if !i < n then fail "trailing input after the s-expression";
  e

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

(* ------------------------------------------------------------------ *)
(* Atoms                                                               *)

let atom = function Atom a -> a | _ -> fail "expected an atom"
let str = function Str s -> s | _ -> fail "expected a string"
let items = function Node l -> l | _ -> fail "expected a list"
(* `(tag a1 ... an)` with exactly the given arity *)
let tagged e = match e with
  | Node (Atom t :: args) -> (t, args)
  | Atom t -> (t, [])
  | _ -> fail "expected a tagged node"

let z_of_string (s : string) : BinNums.coq_Z =
  let n = String.length s in
  if n = 0 then fail "empty number";
  let neg = s.[0] = '-' in
  let start = if neg then 1 else 0 in
  if start >= n then fail "bad number '%s'" s;
  let ten = Camlcoq.Z.of_uint 10 in
  let acc = ref BinNums.Z0 in
  for k = start to n - 1 do
    match s.[k] with
    | '0'..'9' as c ->
        acc := Camlcoq.Z.add (Camlcoq.Z.mul !acc ten) (Camlcoq.Z.of_uint (Char.code c - 48))
    | _ -> fail "bad number '%s'" s
  done;
  if neg then Camlcoq.Z.neg !acc else !acc

let z e = z_of_string (atom e)
let pos e = match z e with
  | BinNums.Zpos p -> p
  | _ -> fail "expected a positive number"
let int32 e = Integers.Int.repr (z e)
let int64 e = Integers.Int64.repr (z e)
let ptrofs e = Integers.Ptrofs.repr (z e)
let bool e = match atom e with "t" -> true | "f" -> false | a -> fail "expected t or f, got '%s'" a

let opt f e = match e with
  | Atom "none" -> None
  | Node [Atom "some"; x] -> Some (f x)
  | _ -> fail "expected none or (some x)"

let arity tag args k =
  if List.length args <> k then fail "'%s' expects %d argument(s), got %d" tag k (List.length args)

(* ------------------------------------------------------------------ *)
(* Types, signatures, external functions (ExportSexp.ml)               *)

let xty e = match atom e with
  | "xbool" -> Xbool | "xint8s" -> Xint8signed | "xint8u" -> Xint8unsigned
  | "xint16s" -> Xint16signed | "xint16u" -> Xint16unsigned | "xint" -> Xint
  | "xfloat" -> Xfloat | "xlong" -> Xlong | "xsingle" -> Xsingle | "xptr" -> Xptr
  | "xany32" -> Xany32 | "xany64" -> Xany64 | "xvoid" -> Xvoid
  | a -> fail "unknown xtype '%s'" a

let bty e = match atom e with
  | "tint" -> Tint | "tfloat" -> Tfloat | "tlong" -> Tlong | "tsingle" -> Tsingle
  | "tany32" -> Tany32 | "tany64" -> Tany64
  | a -> fail "unknown type '%s'" a

let callconv e = match tagged e with
  | "cc", [va; unproto; structret] ->
      { cc_vararg = opt z va; cc_unproto = bool unproto; cc_structret = bool structret }
  | _ -> fail "expected (cc vararg unproto structret)"

let signature e = match tagged e with
  | "sig", [args; res; cc] ->
      { sig_args = List.map xty (items args); sig_res = xty res; sig_cc = callconv cc }
  | _ -> fail "expected (sig args res cc)"

let chunk e = match atom e with
  | "mbool" -> Mbool | "mint8s" -> Mint8signed | "mint8u" -> Mint8unsigned
  | "mint16s" -> Mint16signed | "mint16u" -> Mint16unsigned | "mint32" -> Mint32
  | "mint64" -> Mint64 | "mfloat32" -> Mfloat32 | "mfloat64" -> Mfloat64
  | "many32" -> Many32 | "many64" -> Many64
  | a -> fail "unknown memory chunk '%s'" a

let extfun e =
  let (t, a) = tagged e in
  match t, a with
  | "ef_external", [n; sg] -> EF_external (str n, signature sg)
  | "ef_builtin", [n; sg] -> EF_builtin (str n, signature sg)
  | "ef_runtime", [n; sg] -> EF_runtime (str n, signature sg)
  | "ef_vload", [c] -> EF_vload (chunk c)
  | "ef_vstore", [c] -> EF_vstore (chunk c)
  | "ef_malloc", [] -> EF_malloc
  | "ef_free", [] -> EF_free
  | "ef_memcpy", [sz; al] -> EF_memcpy (z sz, z al)
  | "ef_annot", [k; txt; tys] -> EF_annot (pos k, str txt, List.map bty (items tys))
  | "ef_annot_val", [k; txt; ty] -> EF_annot_val (pos k, str txt, bty ty)
  | "ef_inline_asm", [txt; sg; clob] ->
      EF_inline_asm (str txt, signature sg, List.map str (items clob))
  | "ef_debug", [k; txt; tys] -> EF_debug (pos k, pos txt, List.map bty (items tys))
  | _ -> fail "unknown external function '%s'/%d" t (List.length a)

let init_data e =
  let (t, a) = tagged e in
  match t, a with
  | "i8", [n] -> Init_int8 (int32 n)
  | "i16", [n] -> Init_int16 (int32 n)
  | "i32", [n] -> Init_int32 (int32 n)
  | "i64", [n] -> Init_int64 (int64 n)
  | "f32", [n] -> Init_float32 (Floats.Float32.of_bits (int32 n))
  | "f64", [n] -> Init_float64 (Floats.Float.of_bits (int64 n))
  | "space", [n] -> Init_space (z n)
  | "addrof", [id; o] -> Init_addrof (pos id, ptrofs o)
  | _ -> fail "unknown init_data '%s'/%d" t (List.length a)

(* ExportSexpCminor.globvar: no gvar_info in Asm (unit). *)
let globvar e = match tagged e with
  | "globvar", [inits; ro; vol] ->
      { gvar_info = (); gvar_init = List.map init_data (items inits);
        gvar_readonly = bool ro; gvar_volatile = bool vol }
  | _ -> fail "expected (globvar inits readonly volatile)"

(* ------------------------------------------------------------------ *)
(* Registers, addressing modes, conditions                             *)

let ireg e = match atom e with
  | "rax" -> RAX | "rbx" -> RBX | "rcx" -> RCX | "rdx" -> RDX
  | "rsi" -> RSI | "rdi" -> RDI | "rbp" -> RBP | "rsp" -> RSP
  | "r8" -> R8 | "r9" -> R9 | "r10" -> R10 | "r11" -> R11
  | "r12" -> R12 | "r13" -> R13 | "r14" -> R14 | "r15" -> R15
  | a -> fail "unknown integer register '%s'" a

let freg e = match atom e with
  | "xmm0" -> XMM0 | "xmm1" -> XMM1 | "xmm2" -> XMM2 | "xmm3" -> XMM3
  | "xmm4" -> XMM4 | "xmm5" -> XMM5 | "xmm6" -> XMM6 | "xmm7" -> XMM7
  | "xmm8" -> XMM8 | "xmm9" -> XMM9 | "xmm10" -> XMM10 | "xmm11" -> XMM11
  | "xmm12" -> XMM12 | "xmm13" -> XMM13 | "xmm14" -> XMM14 | "xmm15" -> XMM15
  | a -> fail "unknown float register '%s'" a

let crbit e = match atom e with
  | "zf" -> ZF | "cf" -> CF | "pf" -> PF | "sf" -> SF | "of" -> OF
  | a -> fail "unknown condition bit '%s'" a

let preg e = match tagged e with
  | "pc", [] -> PC | "st0", [] -> ST0 | "ra", [] -> RA
  | "ir", [r] -> IR (ireg r) | "fr", [r] -> FR (freg r) | "cr", [b] -> CR (crbit b)
  | t, _ -> fail "unknown register '%s'" t

let addrmode e = match tagged e with
  | "addrmode", [base; ofs; cst] ->
      let index e = match tagged e with
        | "index", [r; s] -> (ireg r, z s)
        | _ -> fail "expected (index r scale)" in
      let cst = match tagged cst with
        | "imm", [n] -> Datatypes.Coq_inl (z n)
        | "symbol", [id; o] -> Datatypes.Coq_inr (pos id, ptrofs o)
        | _ -> fail "expected (imm n) or (symbol id ofs)" in
      Addrmode (opt ireg base, opt index ofs, cst)
  | _ -> fail "expected (addrmode base index const)"

let testcond e = match atom e with
  | "e" -> Cond_e | "ne" -> Cond_ne | "b" -> Cond_b | "be" -> Cond_be
  | "ae" -> Cond_ae | "a" -> Cond_a | "l" -> Cond_l | "le" -> Cond_le
  | "ge" -> Cond_ge | "g" -> Cond_g | "p" -> Cond_p | "np" -> Cond_np
  | a -> fail "unknown condition '%s'" a

(* ExportSexpOpX86.builtin_arg / builtin_res *)
let rec builtin_arg e =
  let (t, a) = tagged e in
  match t, a with
  | "ba", [x] -> BA (preg x)
  | "ba_int", [n] -> BA_int (int32 n)
  | "ba_long", [n] -> BA_long (int64 n)
  | "ba_float", [n] -> BA_float (Floats.Float.of_bits (int64 n))
  | "ba_single", [n] -> BA_single (Floats.Float32.of_bits (int32 n))
  | "ba_loadstack", [c; o] -> BA_loadstack (chunk c, ptrofs o)
  | "ba_addrstack", [o] -> BA_addrstack (ptrofs o)
  | "ba_loadglobal", [c; id; o] -> BA_loadglobal (chunk c, pos id, ptrofs o)
  | "ba_addrglobal", [id; o] -> BA_addrglobal (pos id, ptrofs o)
  | "ba_splitlong", [hi; lo] -> BA_splitlong (builtin_arg hi, builtin_arg lo)
  | "ba_addptr", [l; r] -> BA_addptr (builtin_arg l, builtin_arg r)
  | _ -> fail "unknown builtin argument '%s'/%d" t (List.length a)

let rec builtin_res e =
  let (t, a) = tagged e in
  match t, a with
  | "br", [x] -> BR (preg x)
  | "br_none", [] -> BR_none
  | "br_splitlong", [hi; lo] -> BR_splitlong (builtin_res hi, builtin_res lo)
  | _ -> fail "unknown builtin result '%s'/%d" t (List.length a)

(* ------------------------------------------------------------------ *)
(* Instructions                                                        *)

let instruction e =
  let (t, a) = tagged e in
  let r1 k = match a with [x] -> k x | _ -> fail "'%s' expects 1 argument" t in
  let r2 k = match a with [x; y] -> k x y | _ -> fail "'%s' expects 2 arguments" t in
  let r3 k = match a with [x; y; w] -> k x y w | _ -> fail "'%s' expects 3 arguments" t in
  let r0 i = arity t a 0; i in
  let ii c = r2 (fun x y -> c (ireg x) (ireg y)) in
  let ff c = r2 (fun x y -> c (freg x) (freg y)) in
  let fi c = r2 (fun x y -> c (freg x) (ireg y)) in
  let if_ c = r2 (fun x y -> c (ireg x) (freg y)) in
  let ia c = r2 (fun x y -> c (ireg x) (addrmode y)) in
  let ai c = r2 (fun x y -> c (addrmode x) (ireg y)) in
  let fa c = r2 (fun x y -> c (freg x) (addrmode y)) in
  let af c = r2 (fun x y -> c (addrmode x) (freg y)) in
  let i32 c = r2 (fun x n -> c (ireg x) (int32 n)) in
  let i64 c = r2 (fun x n -> c (ireg x) (int64 n)) in
  let fff c = r3 (fun x y w -> c (freg x) (freg y) (freg w)) in
  let i1 c = r1 (fun x -> c (ireg x)) in
  let f1 c = r1 (fun x -> c (freg x)) in
  let a1 c = r1 (fun x -> c (addrmode x)) in
  match t with
  | "mov_rr" -> ii (fun x y -> Pmov_rr (x, y)) | "movl_ri" -> i32 (fun x n -> Pmovl_ri (x, n))
  | "movq_ri" -> i64 (fun x n -> Pmovq_ri (x, n))
  | "mov_rs" -> r2 (fun x id -> Pmov_rs (ireg x, pos id))
  | "movl_rm" -> ia (fun x m -> Pmovl_rm (x, m)) | "movq_rm" -> ia (fun x m -> Pmovq_rm (x, m))
  | "movl_mr" -> ai (fun m x -> Pmovl_mr (m, x)) | "movq_mr" -> ai (fun m x -> Pmovq_mr (m, x))
  | "movsd_ff" -> ff (fun x y -> Pmovsd_ff (x, y))
  | "movsd_fi" -> r2 (fun x n -> Pmovsd_fi (freg x, Floats.Float.of_bits (int64 n)))
  | "movsd_fm" -> fa (fun x m -> Pmovsd_fm (x, m)) | "movsd_mf" -> af (fun m x -> Pmovsd_mf (m, x))
  | "movss_fi" -> r2 (fun x n -> Pmovss_fi (freg x, Floats.Float32.of_bits (int32 n)))
  | "movss_fm" -> fa (fun x m -> Pmovss_fm (x, m)) | "movss_mf" -> af (fun m x -> Pmovss_mf (m, x))
  | "fldl_m" -> a1 (fun m -> Pfldl_m m) | "fstpl_m" -> a1 (fun m -> Pfstpl_m m)
  | "flds_m" -> a1 (fun m -> Pflds_m m) | "fstps_m" -> a1 (fun m -> Pfstps_m m)
  | "movb_mr" -> ai (fun m x -> Pmovb_mr (m, x)) | "movw_mr" -> ai (fun m x -> Pmovw_mr (m, x))
  | "movzb_rr" -> ii (fun x y -> Pmovzb_rr (x, y)) | "movzb_rm" -> ia (fun x m -> Pmovzb_rm (x, m))
  | "movsb_rr" -> ii (fun x y -> Pmovsb_rr (x, y)) | "movsb_rm" -> ia (fun x m -> Pmovsb_rm (x, m))
  | "movzw_rr" -> ii (fun x y -> Pmovzw_rr (x, y)) | "movzw_rm" -> ia (fun x m -> Pmovzw_rm (x, m))
  | "movsw_rr" -> ii (fun x y -> Pmovsw_rr (x, y)) | "movsw_rm" -> ia (fun x m -> Pmovsw_rm (x, m))
  | "movzl_rr" -> ii (fun x y -> Pmovzl_rr (x, y)) | "movsl_rr" -> ii (fun x y -> Pmovsl_rr (x, y))
  | "movls_rr" -> i1 (fun x -> Pmovls_rr x)
  | "cvtsd2ss_ff" -> ff (fun x y -> Pcvtsd2ss_ff (x, y))
  | "cvtss2sd_ff" -> ff (fun x y -> Pcvtss2sd_ff (x, y))
  | "cvttsd2si_rf" -> if_ (fun x y -> Pcvttsd2si_rf (x, y))
  | "cvtsi2sd_fr" -> fi (fun x y -> Pcvtsi2sd_fr (x, y))
  | "cvttss2si_rf" -> if_ (fun x y -> Pcvttss2si_rf (x, y))
  | "cvtsi2ss_fr" -> fi (fun x y -> Pcvtsi2ss_fr (x, y))
  | "cvttsd2sl_rf" -> if_ (fun x y -> Pcvttsd2sl_rf (x, y))
  | "cvtsl2sd_fr" -> fi (fun x y -> Pcvtsl2sd_fr (x, y))
  | "cvttss2sl_rf" -> if_ (fun x y -> Pcvttss2sl_rf (x, y))
  | "cvtsl2ss_fr" -> fi (fun x y -> Pcvtsl2ss_fr (x, y))
  | "leal" -> ia (fun x m -> Pleal (x, m)) | "leaq" -> ia (fun x m -> Pleaq (x, m))
  | "negl" -> i1 (fun x -> Pnegl x) | "negq" -> i1 (fun x -> Pnegq x)
  | "addl_ri" -> i32 (fun x n -> Paddl_ri (x, n)) | "addq_ri" -> i64 (fun x n -> Paddq_ri (x, n))
  | "subl_rr" -> ii (fun x y -> Psubl_rr (x, y)) | "subq_rr" -> ii (fun x y -> Psubq_rr (x, y))
  | "imull_rr" -> ii (fun x y -> Pimull_rr (x, y)) | "imulq_rr" -> ii (fun x y -> Pimulq_rr (x, y))
  | "imull_ri" -> i32 (fun x n -> Pimull_ri (x, n)) | "imulq_ri" -> i64 (fun x n -> Pimulq_ri (x, n))
  | "imull_r" -> i1 (fun x -> Pimull_r x) | "imulq_r" -> i1 (fun x -> Pimulq_r x)
  | "mull_r" -> i1 (fun x -> Pmull_r x) | "mulq_r" -> i1 (fun x -> Pmulq_r x)
  | "cltd" -> r0 Pcltd | "cqto" -> r0 Pcqto
  | "divl" -> i1 (fun x -> Pdivl x) | "divq" -> i1 (fun x -> Pdivq x)
  | "idivl" -> i1 (fun x -> Pidivl x) | "idivq" -> i1 (fun x -> Pidivq x)
  | "andl_rr" -> ii (fun x y -> Pandl_rr (x, y)) | "andq_rr" -> ii (fun x y -> Pandq_rr (x, y))
  | "andl_ri" -> i32 (fun x n -> Pandl_ri (x, n)) | "andq_ri" -> i64 (fun x n -> Pandq_ri (x, n))
  | "orl_rr" -> ii (fun x y -> Porl_rr (x, y)) | "orq_rr" -> ii (fun x y -> Porq_rr (x, y))
  | "orl_ri" -> i32 (fun x n -> Porl_ri (x, n)) | "orq_ri" -> i64 (fun x n -> Porq_ri (x, n))
  | "xorl_r" -> i1 (fun x -> Pxorl_r x) | "xorq_r" -> i1 (fun x -> Pxorq_r x)
  | "xorl_rr" -> ii (fun x y -> Pxorl_rr (x, y)) | "xorq_rr" -> ii (fun x y -> Pxorq_rr (x, y))
  | "xorl_ri" -> i32 (fun x n -> Pxorl_ri (x, n)) | "xorq_ri" -> i64 (fun x n -> Pxorq_ri (x, n))
  | "notl" -> i1 (fun x -> Pnotl x) | "notq" -> i1 (fun x -> Pnotq x)
  | "sall_rcl" -> i1 (fun x -> Psall_rcl x) | "salq_rcl" -> i1 (fun x -> Psalq_rcl x)
  | "sall_ri" -> i32 (fun x n -> Psall_ri (x, n)) | "salq_ri" -> i32 (fun x n -> Psalq_ri (x, n))
  | "shrl_rcl" -> i1 (fun x -> Pshrl_rcl x) | "shrq_rcl" -> i1 (fun x -> Pshrq_rcl x)
  | "shrl_ri" -> i32 (fun x n -> Pshrl_ri (x, n)) | "shrq_ri" -> i32 (fun x n -> Pshrq_ri (x, n))
  | "sarl_rcl" -> i1 (fun x -> Psarl_rcl x) | "sarq_rcl" -> i1 (fun x -> Psarq_rcl x)
  | "sarl_ri" -> i32 (fun x n -> Psarl_ri (x, n)) | "sarq_ri" -> i32 (fun x n -> Psarq_ri (x, n))
  | "shld_ri" -> r3 (fun x y n -> Pshld_ri (ireg x, ireg y, int32 n))
  | "rorl_ri" -> i32 (fun x n -> Prorl_ri (x, n)) | "rorq_ri" -> i32 (fun x n -> Prorq_ri (x, n))
  | "cmpl_rr" -> ii (fun x y -> Pcmpl_rr (x, y)) | "cmpq_rr" -> ii (fun x y -> Pcmpq_rr (x, y))
  | "cmpl_ri" -> i32 (fun x n -> Pcmpl_ri (x, n)) | "cmpq_ri" -> i64 (fun x n -> Pcmpq_ri (x, n))
  | "testl_rr" -> ii (fun x y -> Ptestl_rr (x, y)) | "testq_rr" -> ii (fun x y -> Ptestq_rr (x, y))
  | "testl_ri" -> i32 (fun x n -> Ptestl_ri (x, n)) | "testq_ri" -> i64 (fun x n -> Ptestq_ri (x, n))
  | "cmov" -> r3 (fun c x y -> Pcmov (testcond c, ireg x, ireg y))
  | "setcc" -> r2 (fun c x -> Psetcc (testcond c, ireg x))
  | "addd_ff" -> ff (fun x y -> Paddd_ff (x, y)) | "subd_ff" -> ff (fun x y -> Psubd_ff (x, y))
  | "muld_ff" -> ff (fun x y -> Pmuld_ff (x, y)) | "divd_ff" -> ff (fun x y -> Pdivd_ff (x, y))
  | "negd" -> f1 (fun x -> Pnegd x) | "absd" -> f1 (fun x -> Pabsd x)
  | "comisd_ff" -> ff (fun x y -> Pcomisd_ff (x, y)) | "xorpd_f" -> f1 (fun x -> Pxorpd_f x)
  | "adds_ff" -> ff (fun x y -> Padds_ff (x, y)) | "subs_ff" -> ff (fun x y -> Psubs_ff (x, y))
  | "muls_ff" -> ff (fun x y -> Pmuls_ff (x, y)) | "divs_ff" -> ff (fun x y -> Pdivs_ff (x, y))
  | "negs" -> f1 (fun x -> Pnegs x) | "abss" -> f1 (fun x -> Pabss x)
  | "comiss_ff" -> ff (fun x y -> Pcomiss_ff (x, y)) | "xorps_f" -> f1 (fun x -> Pxorps_f x)
  | "jmp_l" -> r1 (fun l -> Pjmp_l (pos l))
  | "jmp_s" -> r2 (fun id sg -> Pjmp_s (pos id, signature sg))
  | "jmp_r" -> r2 (fun r sg -> Pjmp_r (ireg r, signature sg))
  | "jcc" -> r2 (fun c l -> Pjcc (testcond c, pos l))
  | "jcc2" -> r3 (fun c d l -> Pjcc2 (testcond c, testcond d, pos l))
  | "jmptbl" -> r2 (fun r ls -> Pjmptbl (ireg r, List.map pos (items ls)))
  | "call_s" -> r2 (fun id sg -> Pcall_s (pos id, signature sg))
  | "call_r" -> r2 (fun r sg -> Pcall_r (ireg r, signature sg))
  | "ret" -> r0 Pret
  | "mov_rm_a" -> ia (fun x m -> Pmov_rm_a (x, m)) | "mov_mr_a" -> ai (fun m x -> Pmov_mr_a (m, x))
  | "movsd_fm_a" -> fa (fun x m -> Pmovsd_fm_a (x, m))
  | "movsd_mf_a" -> af (fun m x -> Pmovsd_mf_a (m, x))
  | "label" -> r1 (fun l -> Plabel (pos l))
  | "allocframe" -> r3 (fun sz ra link -> Pallocframe (z sz, ptrofs ra, ptrofs link))
  | "freeframe" -> r3 (fun sz ra link -> Pfreeframe (z sz, ptrofs ra, ptrofs link))
  | "builtin" ->
      r3 (fun ef args res ->
        Pbuiltin (extfun ef, List.map builtin_arg (items args), builtin_res res))
  | "adcl_ri" -> i32 (fun x n -> Padcl_ri (x, n)) | "adcl_rr" -> ii (fun x y -> Padcl_rr (x, y))
  | "addl_mi" -> r2 (fun m n -> Paddl_mi (addrmode m, int32 n))
  | "addl_rr" -> ii (fun x y -> Paddl_rr (x, y))
  | "bsfl" -> ii (fun x y -> Pbsfl (x, y)) | "bsfq" -> ii (fun x y -> Pbsfq (x, y))
  | "bsrl" -> ii (fun x y -> Pbsrl (x, y)) | "bsrq" -> ii (fun x y -> Pbsrq (x, y))
  | "bswap64" -> i1 (fun x -> Pbswap64 x) | "bswap32" -> i1 (fun x -> Pbswap32 x)
  | "bswap16" -> i1 (fun x -> Pbswap16 x)
  | "cfi_adjust" -> r1 (fun n -> Pcfi_adjust (int32 n))
  | "fmadd132" -> fff (fun x y w -> Pfmadd132 (x, y, w))
  | "fmadd213" -> fff (fun x y w -> Pfmadd213 (x, y, w))
  | "fmadd231" -> fff (fun x y w -> Pfmadd231 (x, y, w))
  | "fmsub132" -> fff (fun x y w -> Pfmsub132 (x, y, w))
  | "fmsub213" -> fff (fun x y w -> Pfmsub213 (x, y, w))
  | "fmsub231" -> fff (fun x y w -> Pfmsub231 (x, y, w))
  | "fnmadd132" -> fff (fun x y w -> Pfnmadd132 (x, y, w))
  | "fnmadd213" -> fff (fun x y w -> Pfnmadd213 (x, y, w))
  | "fnmadd231" -> fff (fun x y w -> Pfnmadd231 (x, y, w))
  | "fnmsub132" -> fff (fun x y w -> Pfnmsub132 (x, y, w))
  | "fnmsub213" -> fff (fun x y w -> Pfnmsub213 (x, y, w))
  | "fnmsub231" -> fff (fun x y w -> Pfnmsub231 (x, y, w))
  | "maxsd" -> ff (fun x y -> Pmaxsd (x, y)) | "minsd" -> ff (fun x y -> Pminsd (x, y))
  | "movb_rm" -> ia (fun x m -> Pmovb_rm (x, m))
  | "movq_rf" -> if_ (fun x y -> Pmovq_rf (x, y))
  | "movsq_mr" -> af (fun m x -> Pmovsq_mr (m, x))
  | "movsq_rm" -> fa (fun x m -> Pmovsq_rm (x, m))
  | "movsb" -> r0 Pmovsb | "movsw" -> r0 Pmovsw
  | "movw_rm" -> ia (fun x m -> Pmovw_rm (x, m))
  | "nop" -> r0 Pnop | "rep_movsl" -> r0 Prep_movsl
  | "sbbl_rr" -> ii (fun x y -> Psbbl_rr (x, y))
  | "sqrtsd" -> ff (fun x y -> Psqrtsd (x, y))
  | "subl_ri" -> i32 (fun x n -> Psubl_ri (x, n)) | "subq_ri" -> i64 (fun x n -> Psubq_ri (x, n))
  | _ -> fail "unknown Asm instruction '%s'" t

(* ------------------------------------------------------------------ *)
(* Programs                                                            *)

let func e = match tagged e with
  | "fn", [sg; code] -> { fn_sig = signature sg; fn_code = List.map instruction (items code) }
  | _ -> fail "expected (fn sig code)"

let fundef e = match tagged e with
  | "internal", [f] -> Internal (func f)
  | "external", [ef] -> External (extfun ef)
  | (t, _) -> fail "unknown Asm fundef '%s'" t

let globdef e = match tagged e with
  | "gfun", [id; f] -> (pos id, Gfun (fundef f))
  | "gvar", [id; v] -> (pos id, Gvar (globvar v))
  | (t, _) -> fail "unknown global definition '%s'" t

let program (e : sexp) : Asm.program =
  match tagged e with
  | "asm", [defs; public; main] ->
      let field name e = match tagged e with
        | t, [x] when t = name -> x
        | _ -> fail "expected (%s ...)" name in
      { prog_defs = List.map globdef (items (field "defs" defs));
        prog_public = List.map pos (items (field "public" public));
        prog_main = pos (field "main" main) }
  | _ -> fail "expected (asm (defs ...) (public ...) (main ...))"

(* ------------------------------------------------------------------ *)
(* Round trip: re-export with CompCert's exporter, compare as trees    *)

let export_to_string (p : Asm.program) : string =
  let b = Buffer.create 65536 in
  let fmt = Format.formatter_of_buffer b in
  ExportSexpAsm.print_program fmt p;
  Format.pp_print_flush fmt ();
  Buffer.contents b

(* First structural difference, as a path of child indices. *)
let rec first_difference path a b =
  match a, b with
  | Atom x, Atom y when x = y -> None
  | Str x, Str y when x = y -> None
  | Node xs, Node ys ->
      let rec go i xs ys = match xs, ys with
        | [], [] -> None
        | x :: xs, y :: ys ->
            (match first_difference (i :: path) x y with
             | None -> go (i + 1) xs ys
             | d -> d)
        | _ -> Some (List.rev (i :: path)) in
      go 0 xs ys
  | _ -> Some (List.rev path)

let roundtrip_check (input : sexp) (p : Asm.program) : unit =
  let again = parse_string (export_to_string p) in
  match first_difference [] input again with
  | None -> ()
  | Some path ->
      fail "round trip (import, ExportSexpAsm) differs at child path [%s]"
        (String.concat " " (List.map string_of_int path))
