(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's post-RTLgen RTL AST. *)
[@@@warning "-45"]
open Format
open AST
open Datatypes
open RTL

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let atom p s = pp_print_string p s
let opt p f = function None -> atom p "none" | Some x -> node p "some" (fun () -> sp p; f p x)

let reg_or_symbol p = function
  | Coq_inl r -> node p "reg" (fun () -> sp p; pos p r)
  | Coq_inr id -> node p "symbol" (fun () -> sp p; pos p id)

let instruction p = function
  | Inop s -> node p "nop" (fun () -> sp p; pos p s)
  | Iop (op,args,dst,s) -> node p "op" (fun () -> sp p; ExportSexpOp.operation p op; sp p; list p pos args; sp p; pos p dst; sp p; pos p s)
  | Iload (c,a,args,dst,s) -> node p "load" (fun () -> sp p; ExportSexp.chunk p c; sp p; ExportSexpOp.addressing p a; sp p; list p pos args; sp p; pos p dst; sp p; pos p s)
  | Istore (c,a,args,src,s) -> node p "store" (fun () -> sp p; ExportSexp.chunk p c; sp p; ExportSexpOp.addressing p a; sp p; list p pos args; sp p; pos p src; sp p; pos p s)
  | Icall (sg,fn,args,dst,s) -> node p "call" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn; sp p; list p pos args; sp p; pos p dst; sp p; pos p s)
  | Itailcall (sg,fn,args) -> node p "tailcall" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn; sp p; list p pos args)
  | Ibuiltin (ef,args,dst,s) -> node p "builtin" (fun () -> sp p; ExportSexp.extfun p ef; sp p; list p (ExportSexpOp.builtin_arg pos) args; sp p; ExportSexpOp.builtin_res pos p dst; sp p; pos p s)
  | Icond (c,args,y,n) -> node p "cond" (fun () -> sp p; ExportSexpOp.condition p c; sp p; list p pos args; sp p; pos p y; sp p; pos p n)
  | Ijumptable (r,t) -> node p "jumptable" (fun () -> sp p; pos p r; sp p; list p pos t)
  | Ireturn r -> node p "return" (fun () -> sp p; opt p pos r)

let code_entry p (pc,i) = node p "instruction" (fun () -> sp p; pos p pc; sp p; instruction p i)
let func p f = node p "fn" (fun () -> sp p; ExportSexp.signature p f.fn_sig; sp p; list p pos f.fn_params; sp p; z p f.fn_stacksize; sp p; list p code_entry (Maps.PTree.elements f.fn_code); sp p; pos p f.fn_entrypoint)
let fundef p = function Internal f -> node p "internal" (fun () -> sp p; func p f) | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)
let globdef p (id,g) = match g with Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f) | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexpCminor.globvar p v)
let print_program p prog =
  pp_set_margin p 100; fprintf p "@[<hv 1>(rtl@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs); fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public); fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main); fprintf p ")@]@."
