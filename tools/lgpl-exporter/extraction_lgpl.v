(* Extraction driver of csyntax2sexp-lgpl: the OCaml code of the LGPL part
   of CompCert 3.17 that the exporter links.

   Adapted (compcertlean, 2026-11-04) from CompCert 3.17's
   extraction/extraction.v and x86/extractionMachdep.v (The Compcert verified
   compiler, Xavier Leroy, INRIA Paris-Rocquencourt; Copyright Institut
   National de Recherche en Informatique et en Automatique; all rights
   reserved), both distributed under the GNU Lesser General Public License,
   version 2.1 or later (and the INRIA Non-Commercial License Agreement); this
   file is distributed under the LGPL 2.1 or later.  Changes: it Requires
   only LGPL-dual CompCert files (the roots lib/{Coqlib,Wfsimpl,Decidableplus,
   Integers,Floats,Maps}.v, common/{Errors,AST,Values,Memory}.v,
   x86_64/Archi.v, cfrontend/{Ctypes,Cop,Csyntax,Ctyping}.v,
   cparser/{Cabs,Parser}.v and their Require closure: lib/{Axioms,
   IEEE754_extra,Intv,Zbits}.v, common/{Builtins0,Builtins,Events,
   Globalenvs,Linking,Memdata,Memtype,Smallstep}.v, cfrontend/Csem.v,
   x86/Builtins1.v), Flocq, MenhirLib and Coq's standard library; it keeps only the directives that concern those
   modules; it extracts whole modules (those the exporter's OCaml code
   refers to: Integers, Floats, Maps, Errors, AST, Values, Memory, Archi,
   Ctypes, Cop, Csyntax, Ctyping, Cabs, Parser, and Coq's BinPos, BinNat,
   BinInt for lib/Camlcoq.ml; Flocq's Binary comes with Floats) instead of the compiler's entry points.

   Run by compcert-port/tools/build-csyntax2sexp-lgpl.sh with coqc on the .v
   files of compcert-port/CompCert-3.17.tar (cparser/Parser.v generated from
   cparser/Parser.vy by menhir --coq). *)

From Coq Require DecidableClass.
Require compcert.lib.Coqlib compcert.lib.Wfsimpl compcert.lib.Decidableplus.
Require compcert.lib.Integers compcert.lib.Floats compcert.lib.Maps.
Require compcert.common.Errors compcert.common.AST compcert.common.Values
        compcert.common.Memory.
Require compcert.x86_64.Archi.
Require compcert.cfrontend.Ctypes compcert.cfrontend.Cop
        compcert.cfrontend.Csyntax compcert.cfrontend.Ctyping.
Require compcert.cparser.Cabs compcert.cparser.Parser.
From Coq Require PArith.BinPos NArith.BinNat ZArith.BinInt.

(* Standard lib *)
From Coq Require Import ExtrOcamlBasic ExtrOcamlNativeString.

(* Coqlib *)
Extract Inlined Constant Coqlib.proj_sumbool => "(fun x -> x)".

(* Datatypes *)
Extract Inlined Constant Datatypes.fst => "fst".
Extract Inlined Constant Datatypes.snd => "snd".

(* Decidable *)
Extraction Inline DecidableClass.Decidable_witness DecidableClass.decide
   Decidableplus.Decidable_and Decidableplus.Decidable_or
   Decidableplus.Decidable_not Decidableplus.Decidable_implies.

(* Wfsimpl *)
Extraction Inline Wfsimpl.Fix Wfsimpl.Fixm.

(* Memory - work around an extraction bug. *)
Extraction NoInline Memory.Mem.valid_pointer.

(* Errors *)
Extraction Inline Errors.bind Errors.bind2.

(* Cabs *)
Extract Constant Cabs.loc =>
"{ lineno : int;
   filename: string;
   byteno: int;
   ident : int;
 }".
Extract Inlined Constant Cabs.string => "String.t".
Extract Constant Cabs.char_code => "int64".

(* Processor-specific directive (x86/extractionMachdep.v) *)
Extract Constant Archi.win64 =>
  "match Configuration.system with
    | ""cygwin"" when ptr64 -> true
    | _ -> false".

(* Avoid name clashes *)
Extraction Blacklist List String Int.

(* As in extraction.v. *)
Set Extraction AccessOpaque.

Cd "extraction".

Separate Extraction
   compcert.lib.Integers compcert.lib.Floats compcert.lib.Maps
   compcert.common.Errors compcert.common.AST compcert.common.Values
   compcert.common.Memory
   compcert.x86_64.Archi
   compcert.cfrontend.Ctypes compcert.cfrontend.Cop
   compcert.cfrontend.Csyntax compcert.cfrontend.Ctyping
   compcert.cparser.Cabs compcert.cparser.Parser
   Coq.PArith.BinPos Coq.NArith.BinNat Coq.ZArith.BinInt.
