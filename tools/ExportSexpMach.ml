(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's x86-64 Mach AST. *)
[@@@warning "-45"]
open Format
open AST
open Integers
open Mach

let z = ExportSexp.z
let pos = ExportSexp.pos
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let mreg = ExportSexpLinear.mreg
let reg_or_symbol = ExportSexpLinear.reg_or_symbol

let instruction p = function
  | Mgetstack (ofs, ty, dst) ->
      node p "getstack" (fun () -> sp p; z p (Ptrofs.unsigned ofs); sp p;
        ExportSexp.bty p ty; sp p; mreg p dst)
  | Msetstack (src, ofs, ty) ->
      node p "setstack" (fun () -> sp p; mreg p src; sp p;
        z p (Ptrofs.unsigned ofs); sp p; ExportSexp.bty p ty)
  | Mgetparam (ofs, ty, dst) ->
      node p "getparam" (fun () -> sp p; z p (Ptrofs.unsigned ofs); sp p;
        ExportSexp.bty p ty; sp p; mreg p dst)
  | Mop (op, args, dst) ->
      node p "op" (fun () -> sp p; ExportSexpOp.operation p op; sp p;
        list p mreg args; sp p; mreg p dst)
  | Mload (chunk, addr, args, dst) ->
      node p "load" (fun () -> sp p; ExportSexp.chunk p chunk; sp p;
        ExportSexpOp.addressing p addr; sp p; list p mreg args; sp p; mreg p dst)
  | Mstore (chunk, addr, args, src) ->
      node p "store" (fun () -> sp p; ExportSexp.chunk p chunk; sp p;
        ExportSexpOp.addressing p addr; sp p; list p mreg args; sp p; mreg p src)
  | Mcall (sg, fn) ->
      node p "call" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn)
  | Mtailcall (sg, fn) ->
      node p "tailcall" (fun () -> sp p; ExportSexp.signature p sg; sp p; reg_or_symbol p fn)
  | Mbuiltin (ef, args, dst) ->
      node p "builtin" (fun () -> sp p; ExportSexp.extfun p ef; sp p;
        list p (ExportSexpOp.builtin_arg mreg) args; sp p;
        ExportSexpOp.builtin_res mreg p dst)
  | Mlabel lbl -> node p "label" (fun () -> sp p; pos p lbl)
  | Mgoto lbl -> node p "goto" (fun () -> sp p; pos p lbl)
  | Mcond (cond, args, lbl) ->
      node p "cond" (fun () -> sp p; ExportSexpOp.condition p cond; sp p;
        list p mreg args; sp p; pos p lbl)
  | Mjumptable (arg, table) ->
      node p "jumptable" (fun () -> sp p; mreg p arg; sp p; list p pos table)
  | Mreturn -> pp_print_string p "return"

let func p f = node p "fn" (fun () ->
  sp p; ExportSexp.signature p f.fn_sig;
  sp p; list p instruction f.fn_code;
  sp p; z p f.fn_stacksize;
  sp p; z p (Ptrofs.unsigned f.fn_link_ofs);
  sp p; z p (Ptrofs.unsigned f.fn_retaddr_ofs))

let fundef p = function
  | Internal f -> node p "internal" (fun () -> sp p; func p f)
  | External ef -> node p "external" (fun () -> sp p; ExportSexp.extfun p ef)

let globdef p (id, g) = match g with
  | Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f)
  | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexpCminor.globvar p v)

let print_program p prog =
  pp_set_margin p 100; fprintf p "@[<hv 1>(mach@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs); fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public); fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main); fprintf p ")@]@."
