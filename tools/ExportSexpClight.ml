(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Export a Clight program as an s-expression.

   The counterpart of CompCert's export/ExportClight.ml, which prints the same
   AST as Coq source.  Here it is an s-expression, so that the Lean port can
   read it and compare it, tree for tree, with the Clight its own
   SimplExpr/SimplLocals produce.

   Everything below the level of statements and expressions -- types, operators,
   external functions, initialisation data -- is shared with ExportSexp.ml, so
   the two dialects agree on every leaf. *)

[@@@warning "-45"]

open Format
open Camlcoq
open AST
open Ctypes
open Clight

let z = ExportSexp.z
let pos = ExportSexp.pos
let str = ExportSexp.str
let node = ExportSexp.node
let list = ExportSexp.list
let sp = ExportSexp.sp
let typ = ExportSexp.typ
let callconv = ExportSexp.callconv
let extfun = ExportSexp.extfun

let opt p elt = function
  | None -> pp_print_string p "none"
  | Some x -> node p "some" (fun () -> sp p; elt p x)

(* ------------------------------------------------------------------ *)
(* Expressions                                                         *)

let rec expr p = function
  | Econst_int (n, t) -> node p "const_int" (fun () -> sp p; z p n; sp p; typ p t)
  | Econst_float (n, t) ->
      node p "const_float" (fun () -> sp p; z p (Floats.Float.to_bits n); sp p; typ p t)
  | Econst_single (n, t) ->
      node p "const_single" (fun () -> sp p; z p (Floats.Float32.to_bits n); sp p; typ p t)
  | Econst_long (n, t) -> node p "const_long" (fun () -> sp p; z p n; sp p; typ p t)
  | Evar (x, t) -> node p "var" (fun () -> sp p; pos p x; sp p; typ p t)
  | Etempvar (x, t) -> node p "tempvar" (fun () -> sp p; pos p x; sp p; typ p t)
  | Ederef (a, t) -> node p "deref" (fun () -> sp p; expr p a; sp p; typ p t)
  | Eaddrof (a, t) -> node p "addrof" (fun () -> sp p; expr p a; sp p; typ p t)
  | Eunop (o, a, t) ->
      node p "unop" (fun () -> sp p; ExportSexp.unop p o; sp p; expr p a; sp p; typ p t)
  | Ebinop (o, a1, a2, t) ->
      node p "binop" (fun () ->
          sp p; ExportSexp.binop p o; sp p; expr p a1; sp p; expr p a2; sp p; typ p t)
  | Ecast (a, t) -> node p "cast" (fun () -> sp p; expr p a; sp p; typ p t)
  | Efield (a, f, t) ->
      node p "field" (fun () -> sp p; expr p a; sp p; pos p f; sp p; typ p t)
  | Esizeof (t1, t) -> node p "sizeof" (fun () -> sp p; typ p t1; sp p; typ p t)
  | Ealignof (t1, t) -> node p "alignof" (fun () -> sp p; typ p t1; sp p; typ p t)

(* ------------------------------------------------------------------ *)
(* Statements                                                          *)

let rec stmt p = function
  | Sskip -> pp_print_string p "skip"
  | Sassign (a1, a2) -> node p "assign" (fun () -> sp p; expr p a1; sp p; expr p a2)
  | Sset (id, a) -> node p "set" (fun () -> sp p; pos p id; sp p; expr p a)
  | Scall (optid, a, al) ->
      node p "call" (fun () ->
          sp p; opt p pos optid; sp p; expr p a; sp p; list p expr al)
  | Sbuiltin (optid, ef, tyargs, al) ->
      node p "builtin" (fun () ->
          sp p; opt p pos optid; sp p; extfun p ef;
          sp p; list p typ tyargs; sp p; list p expr al)
  | Ssequence (s1, s2) -> node p "seq" (fun () -> sp p; stmt p s1; sp p; stmt p s2)
  | Sifthenelse (a, s1, s2) ->
      node p "if" (fun () -> sp p; expr p a; sp p; stmt p s1; sp p; stmt p s2)
  | Sloop (s1, s2) -> node p "loop" (fun () -> sp p; stmt p s1; sp p; stmt p s2)
  | Sbreak -> pp_print_string p "break"
  | Scontinue -> pp_print_string p "continue"
  | Sreturn None -> pp_print_string p "return"
  | Sreturn (Some a) -> node p "return" (fun () -> sp p; expr p a)
  | Sswitch (a, ls) -> node p "switch" (fun () -> sp p; expr p a; sp p; lblstmts p ls)
  | Slabel (l, s) -> node p "label" (fun () -> sp p; pos p l; sp p; stmt p s)
  | Sgoto l -> node p "goto" (fun () -> sp p; pos p l)

and lblstmts p ls =
  let rec elems = function LSnil -> [] | LScons (c, s, l) -> (c, s) :: elems l in
  list p
    (fun p (c, s) ->
      match c with
      | None -> node p "default" (fun () -> sp p; stmt p s)
      | Some n -> node p "case" (fun () -> sp p; z p n; sp p; stmt p s))
    (elems ls)

(* ------------------------------------------------------------------ *)
(* Definitions and programs                                            *)

let param = ExportSexp.param

let func p (f : Clight.coq_function) =
  node p "fn" (fun () ->
      sp p; typ p f.fn_return;
      sp p; callconv p f.fn_callconv;
      sp p; list p param f.fn_params;
      sp p; list p param f.fn_vars;
      sp p; list p param f.fn_temps;
      sp p; stmt p f.fn_body)

let fundef p = function
  | Internal f -> node p "internal" (fun () -> sp p; func p f)
  | External (ef, args, res, cc) ->
      node p "external" (fun () ->
          sp p; extfun p ef; sp p; list p typ args; sp p; typ p res; sp p; callconv p cc)

let globdef p (id, g) =
  match g with
  | Gfun f -> node p "gfun" (fun () -> sp p; pos p id; sp p; fundef p f)
  | Gvar v -> node p "gvar" (fun () -> sp p; pos p id; sp p; ExportSexp.globvar p v)

(* Every identifier mentioned anywhere, with its source name.  Temporaries
   created by SimplExpr have no source name, so `extern_atom` gives them "$N";
   they are listed all the same, so that a trace of the Clight program is
   readable. *)
let name_table p (prog : Clight.program) =
  let seen = Hashtbl.create 97 in
  (* Keyed by the positive itself, not `P.to_int`: with `-canonical-idents`
     identifiers exceed 63 bits. *)
  let add id = if not (Hashtbl.mem seen id) then
                 Hashtbl.add seen id (extern_atom id) in
  List.iter (fun (id, _) -> add id) prog.prog_defs;
  List.iter add prog.prog_public;
  add prog.prog_main;
  List.iter
    (fun (Composite (id, _, ms, _)) ->
      add id; List.iter (fun m -> add (name_member m)) ms)
    prog.prog_types;
  let rec add_labels s =
    match s with
    | Ssequence (s1, s2) | Sifthenelse (_, s1, s2) | Sloop (s1, s2) ->
        add_labels s1; add_labels s2
    | Sswitch (_, ls) -> add_case_labels ls
    | Slabel (l, s1) -> add l; add_labels s1
    | Sgoto l -> add l
    | _ -> ()
  and add_case_labels = function
    | LSnil -> ()
    | LScons (_, s, rem) -> add_labels s; add_case_labels rem in
  List.iter
    (fun (_, g) ->
      match g with
      | Gfun (Internal f) ->
          List.iter (fun (id, _) -> add id) f.fn_params;
          List.iter (fun (id, _) -> add id) f.fn_vars;
          List.iter (fun (id, _) -> add id) f.fn_temps;
          add_labels f.fn_body
      | _ -> ())
    prog.prog_defs;
  let l = Hashtbl.fold (fun k v acc -> (k, v) :: acc) seen [] in
  let l = List.sort (fun (a, _) (b, _) -> P.compare a b) l in
  list p (fun p (k, v) ->
      fprintf p "@[<hv 1>("; pos p k; sp p; str p v; fprintf p ")@]") l

let print_program p (prog : Clight.program) sourcename fui =
  pp_set_margin p 100;
  fprintf p "@[<hv 1>(clight@ ";
  node p "source" (fun () -> sp p; str p sourcename);
  fprintf p "@ ";
  node p "first-unused-ident" (fun () -> sp p; pos p fui);
  fprintf p "@ ";
  node p "names" (fun () -> sp p; name_table p prog);
  fprintf p "@ ";
  node p "types" (fun () -> sp p; list p ExportSexp.composite_def prog.prog_types);
  fprintf p "@ ";
  node p "defs" (fun () -> sp p; list p globdef prog.prog_defs);
  fprintf p "@ ";
  node p "public" (fun () -> sp p; list p pos prog.prog_public);
  fprintf p "@ ";
  node p "main" (fun () -> sp p; pos p prog.prog_main);
  fprintf p ")@]@.";
  ()
