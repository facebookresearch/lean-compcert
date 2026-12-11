(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's post-Selection CminorSel AST. *)
[@@@warning "-45"]
open Format
open Camlcoq
open AST
open Datatypes
open CminorSel

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let atom p s = pp_print_string p s
let opt p f = function None -> atom p "none" | Some x -> node p "some" (fun () -> sp p; f p x)
let nat p n = let rec loop a = function O -> a | S n -> loop (a + 1) n in pp_print_int p (loop 0 n)

let rec expr p = function
  | Evar id -> node p "var" (fun () -> sp p; pos p id)
  | Eop (op,args) -> node p "op" (fun () -> sp p; ExportSexpOp.operation p op; sp p; exprlist p args)
  | Eload (c,a,args) -> node p "load" (fun () -> sp p; ExportSexp.chunk p c; sp p; ExportSexpOp.addressing p a; sp p; exprlist p args)
  | Econdition (c,y,n) -> node p "condition" (fun () -> sp p; condexpr p c; sp p; expr p y; sp p; expr p n)
  | Elet (v,b) -> node p "let" (fun () -> sp p; expr p v; sp p; expr p b)
  | Eletvar n -> node p "letvar" (fun () -> sp p; nat p n)
  | Ebuiltin (ef,args) -> node p "builtin" (fun () -> sp p; ExportSexp.extfun p ef; sp p; exprlist p args)
  | Eexternal (id,sg,args) -> node p "external" (fun () -> sp p; pos p id; sp p; ExportSexp.signature p sg; sp p; exprlist p args)
and exprlist p args =
  let rec elems = function Enil -> [] | Econs (e,es) -> e :: elems es in
  list p expr (elems args)
and condexpr p = function
  | CEcond (c,args) -> node p "cond" (fun () -> sp p; ExportSexpOp.condition p c; sp p; exprlist p args)
  | CEcondition (c,y,n) -> node p "condif" (fun () -> sp p; condexpr p c; sp p; condexpr p y; sp p; condexpr p n)
  | CElet (v,b) -> node p "condlet" (fun () -> sp p; expr p v; sp p; condexpr p b)

let rec exitexpr p = function
  | XEexit n -> node p "exit" (fun () -> sp p; nat p n)
  | XEjumptable (e,t) -> node p "jumptable" (fun () -> sp p; expr p e; sp p; list p nat t)
  | XEcondition (c,y,n) -> node p "exitif" (fun () -> sp p; condexpr p c; sp p; exitexpr p y; sp p; exitexpr p n)
  | XElet (v,b) -> node p "exitlet" (fun () -> sp p; expr p v; sp p; exitexpr p b)

let expr_or_symbol p = function
  | Coq_inl e -> node p "expr" (fun () -> sp p; expr p e)
  | Coq_inr id -> node p "symbol" (fun () -> sp p; pos p id)

let rec stmt p = function
  | Sskip -> atom p "skip"
  | Sassign (id,e) -> node p "assign" (fun () -> sp p; pos p id; sp p; expr p e)
  | Sstore (c,a,args,v) -> node p "store" (fun () -> sp p; ExportSexp.chunk p c; sp p; ExportSexpOp.addressing p a; sp p; exprlist p args; sp p; expr p v)
  | Scall (dst,sg,fn,args) -> node p "call" (fun () -> sp p; opt p pos dst; sp p; ExportSexp.signature p sg; sp p; expr_or_symbol p fn; sp p; exprlist p args)
  | Stailcall (sg,fn,args) -> node p "tailcall" (fun () -> sp p; ExportSexp.signature p sg; sp p; expr_or_symbol p fn; sp p; exprlist p args)
  | Sbuiltin (dst,ef,args) -> node p "builtin" (fun () -> sp p; ExportSexpOp.builtin_res pos p dst; sp p; ExportSexp.extfun p ef; sp p; list p (ExportSexpOp.builtin_arg expr) args)
  | Sseq (a,b) -> node p "seq" (fun () -> sp p; stmt p a; sp p; stmt p b)
  | Sifthenelse (c,y,n) -> node p "if" (fun () -> sp p; condexpr p c; sp p; stmt p y; sp p; stmt p n)
  | Sloop s -> node p "loop" (fun () -> sp p; stmt p s)
  | Sblock s -> node p "block" (fun () -> sp p; stmt p s)
  | Sexit n -> node p "exit" (fun () -> sp p; nat p n)
  | Sswitch e -> node p "switch" (fun () -> sp p; exitexpr p e)
  | Sreturn e -> node p "return" (fun () -> sp p; opt p expr e)
  | Slabel (id,s) -> node p "label" (fun () -> sp p; pos p id; sp p; stmt p s)
  | Sgoto id -> node p "goto" (fun () -> sp p; pos p id)

let func p f = node p "fn" (fun () -> sp p; ExportSexp.signature p f.fn_sig; sp p; list p pos f.fn_params; sp p; list p pos f.fn_vars; sp p; z p f.fn_stackspace; sp p; stmt p f.fn_body)
let fundef p = function Internal f -> node p "internal" (fun () -> sp p; func p f) | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)
let globdef p (id,g) = match g with Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f) | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexpCminor.globvar p v)
let print_program p prog =
  pp_set_margin p 100; fprintf p "@[<hv 1>(cminorsel@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs); fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public); fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main); fprintf p ")@]@."
