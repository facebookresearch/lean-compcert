(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Stable s-expression export of CompCert's Csharpminor AST. *)
[@@@warning "-45"]
open Format
open Camlcoq
open AST
open Csharpminor
let z=ExportSexp.z and pos=ExportSexp.pos and node=ExportSexp.node and list=ExportSexp.list and sp=ExportSexp.sp
let opt p f = function None -> pp_print_string p "none" | Some x -> node p "some" (fun()->sp p; f p x)
let nat p n = let rec go a = function Datatypes.O->a | Datatypes.S n->go (a+1) n in pp_print_int p (go 0 n)
let constant p = function
 | Ointconst n->node p "int" (fun()->sp p;z p n) | Ofloatconst n->node p "float" (fun()->sp p;z p (Floats.Float.to_bits n))
 | Osingleconst n->node p "single" (fun()->sp p;z p (Floats.Float32.to_bits n)) | Olongconst n->node p "long" (fun()->sp p;z p n)
let rec expr p = function
 | Evar x->node p "var" (fun()->sp p;pos p x) | Eaddrof x->node p "addrof" (fun()->sp p;pos p x)
 | Econst c->node p "const" (fun()->sp p;constant p c)
 | Eunop(o,e)->node p "unop" (fun()->sp p;ExportSexpCminor.unop p o;sp p;expr p e)
 | Ebinop(o,a,b)->node p "binop" (fun()->sp p;ExportSexpCminor.binop p o;sp p;expr p a;sp p;expr p b)
 | Eload(c,e)->node p "load" (fun()->sp p;ExportSexp.chunk p c;sp p;expr p e)
let rec stmt p = function
 | Sskip->pp_print_string p "skip" | Sset(x,e)->node p "set" (fun()->sp p;pos p x;sp p;expr p e)
 | Sstore(c,a,v)->node p "store" (fun()->sp p;ExportSexp.chunk p c;sp p;expr p a;sp p;expr p v)
 | Scall(x,sg,fn,args)->node p "call" (fun()->sp p;opt p pos x;sp p;ExportSexp.signature p sg;sp p;expr p fn;sp p;list p expr args)
 | Sbuiltin(x,ef,args)->node p "builtin" (fun()->sp p;opt p pos x;sp p;ExportSexp.extfun p ef;sp p;list p expr args)
 | Sseq(a,b)->node p "seq" (fun()->sp p;stmt p a;sp p;stmt p b) | Sifthenelse(e,a,b)->node p "if" (fun()->sp p;expr p e;sp p;stmt p a;sp p;stmt p b)
 | Sloop s->node p "loop" (fun()->sp p;stmt p s) | Sblock s->node p "block" (fun()->sp p;stmt p s)
 | Sexit n->node p "exit" (fun()->sp p;nat p n) | Sswitch(l,e,cs)->node p "switch" (fun()->sp p;ExportSexp.bool p l;sp p;expr p e;sp p;lbl p cs)
 | Sreturn e->node p "return" (fun()->sp p;opt p expr e) | Slabel(x,s)->node p "label" (fun()->sp p;pos p x;sp p;stmt p s) | Sgoto x->node p "goto" (fun()->sp p;pos p x)
and lbl p = function LSnil->pp_print_string p "nil" | LScons(c,s,r)->node p "cons" (fun()->sp p;opt p z c;sp p;stmt p s;sp p;lbl p r)
let pairz p (x,n)=node p "var" (fun()->sp p;pos p x;sp p;z p n)
let func p f=node p "fn" (fun()->sp p;ExportSexp.signature p f.fn_sig;sp p;list p pos f.fn_params;sp p;list p pairz f.fn_vars;sp p;list p pos f.fn_temps;sp p;stmt p f.fn_body)
let fundef p=function Internal f->node p "internal" (fun()->sp p;func p f)|External ef->node p "external" (fun()->sp p;ExportSexp.extfun p ef)
let globvar p v=node p "globvar" (fun()->sp p;list p ExportSexp.init_data v.gvar_init;sp p;ExportSexp.bool p v.gvar_readonly;sp p;ExportSexp.bool p v.gvar_volatile)
let globdef p (id,g)=match g with Gfun f->node p "gfun" (fun()->sp p;pos p id;sp p;fundef p f)|Gvar v->node p "gvar" (fun()->sp p;pos p id;sp p;globvar p v)
let print_program p prog=pp_set_margin p 100;fprintf p "@[<hv 1>(csharpminor@ ";node p "defs" (fun()->sp p;list p globdef prog.prog_defs);fprintf p "@ ";node p "public" (fun()->sp p;list p pos prog.prog_public);fprintf p "@ ";node p "main" (fun()->sp p;pos p prog.prog_main);fprintf p ")@]@."
