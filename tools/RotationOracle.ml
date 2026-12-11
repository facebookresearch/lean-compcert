(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* CompCert 3.17 oracle for word rotations.  The Ororimm/Ororlimm rows use
   precisely the integer primitive occurring in Op.eval_operation. *)

open Camlcoq
open Integers

let amounts = [31l; 32l; 63l; 64l; 255l]

let values32 = [0l; 1l; Int32.min_int; -1985229329l; -1l]
let values64 = [0L; 1L; Stdlib.Int64.min_int; 81985529216486895L; -1L]

let print32 tag op value amount =
  let x = coqint_of_camlint value in
  let n = coqint_of_camlint amount in
  Printf.printf "%s\t%s\t%s\t%s\n" tag
    (Z.to_string (Int.unsigned x))
    (Z.to_string (Int.unsigned n))
    (Z.to_string (Int.unsigned (op x n)))

let print64 tag op value amount =
  let x = coqint_of_camlint64 value in
  let n = coqint_of_camlint amount in
  Printf.printf "%s\t%s\t%s\t%s\n" tag
    (Z.to_string (Int64.unsigned x))
    (Z.to_string (Int.unsigned n))
    (Z.to_string (Int64.unsigned (op x (Int64.repr (Int.unsigned n)))))

let () =
  List.iter (fun value -> List.iter (fun amount ->
    print32 "wrd-ror32" Int.ror value amount;
    print32 "wrd-rol32" Int.rol value amount;
    print32 "Ororimm" Int.ror value amount
  ) amounts) values32;
  List.iter (fun value -> List.iter (fun amount ->
    print64 "wrd-ror64" Int64.ror value amount;
    print64 "wrd-rol64" Int64.rol value amount;
    print64 "Ororlimm" Int64.ror value amount
  ) amounts) values64
