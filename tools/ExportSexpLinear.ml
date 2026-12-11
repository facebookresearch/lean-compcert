(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's Linear AST. *)
[@@@warning "-45"]
open Format
open AST
open Datatypes
open Locations
open Linear

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let atom p s = pp_print_string p s

let mreg p r = ExportSexp.pos p (Machregs.IndexedMreg.index r)

let slot p = function
  | Local -> atom p "local"
  | Incoming -> atom p "incoming"
  | Outgoing -> atom p "outgoing"

let loc p = function
  | R r -> node p "reg" (fun () -> sp p; mreg p r)
  | S (sl, ofs, ty) ->
      node p "stack" (fun () -> sp p; slot p sl; sp p; z p ofs;
        sp p; ExportSexp.bty p ty)

let reg_or_symbol p = function
  | Coq_inl r -> node p "reg" (fun () -> sp p; mreg p r)
  | Coq_inr id -> node p "symbol" (fun () -> sp p; pos p id)

let instruction p = function
  | Lgetstack (sl, ofs, ty, dst) ->
      node p "getstack" (fun () -> sp p; slot p sl; sp p; z p ofs;
        sp p; ExportSexp.bty p ty; sp p; mreg p dst)
  | Lsetstack (src, sl, ofs, ty) ->
      node p "setstack" (fun () -> sp p; mreg p src; sp p; slot p sl;
        sp p; z p ofs; sp p; ExportSexp.bty p ty)
  | Lop (op, args, dst) ->
      node p "op" (fun () -> sp p; ExportSexpOp.operation p op; sp p;
        list p mreg args; sp p; mreg p dst)
  | Lload (chunk, addr, args, dst) ->
      node p "load" (fun () -> sp p; ExportSexp.chunk p chunk; sp p;
        ExportSexpOp.addressing p addr; sp p; list p mreg args; sp p; mreg p dst)
  | Lstore (chunk, addr, args, src) ->
      node p "store" (fun () -> sp p; ExportSexp.chunk p chunk; sp p;
        ExportSexpOp.addressing p addr; sp p; list p mreg args; sp p; mreg p src)
  | Lcall (sg, fn) ->
      node p "call" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn)
  | Ltailcall (sg, fn) ->
      node p "tailcall" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn)
  | Lbuiltin (ef, args, dst) ->
      node p "builtin" (fun () -> sp p; ExportSexp.extfun p ef; sp p;
        list p (ExportSexpOp.builtin_arg loc) args; sp p;
        ExportSexpOp.builtin_res mreg p dst)
  | Llabel lbl -> node p "label" (fun () -> sp p; pos p lbl)
  | Lgoto lbl -> node p "goto" (fun () -> sp p; pos p lbl)
  | Lcond (cond, args, lbl) ->
      node p "cond" (fun () -> sp p; ExportSexpOp.condition p cond; sp p;
        list p mreg args; sp p; pos p lbl)
  | Ljumptable (arg, table) ->
      node p "jumptable" (fun () -> sp p; mreg p arg; sp p; list p pos table)
  | Lreturn -> atom p "return"

let func p f = node p "fn" (fun () ->
  sp p; ExportSexp.signature p f.fn_sig;
  sp p; z p f.fn_stacksize;
  sp p; list p instruction f.fn_code)

let fundef p = function
  | Internal f -> node p "internal" (fun () -> sp p; func p f)
  | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)

let globdef p (id, g) = match g with
  | Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f)
  | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexpCminor.globvar p v)

let print_program p prog =
  pp_set_margin p 100; fprintf p "@[<hv 1>(linear@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs); fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public); fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main); fprintf p ")@]@."
