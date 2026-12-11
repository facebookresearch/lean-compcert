(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Differential oracle for Float{,32}.compare on representative IEEE values. *)
open Camlcoq

let f64 b = Floats.Float.of_bits (Integers.Int64.repr (coqint_of_camlint64 b))
let f32 b = Floats.Float32.of_bits (Integers.Int.repr (coqint_of_camlint b))

let tag = function
  | None -> "none"
  | Some Datatypes.Eq -> "eq"
  | Some Datatypes.Lt -> "lt"
  | Some Datatypes.Gt -> "gt"

let values64 = [
  0x0000000000000000L; 0x8000000000000000L;
  0x0000000000000001L; 0x8000000000000001L;
  0x000fffffffffffffL; 0x800fffffffffffffL;
  0x0010000000000000L; 0x8010000000000000L;
  0x3fe0000000000000L; 0xbfe0000000000000L;
  0x3ff0000000000000L; 0xbff0000000000000L;
  0x7fefffffffffffffL; 0xffefffffffffffffL;
  0x7ff0000000000000L; 0xfff0000000000000L;
  0x7ff0000000000001L; 0xfff0000000000001L;
  0x7ff8000000000000L; 0xfff8000000000000L;
  0x7ff8123456789abcL; 0xfff8123456789abcL
]

let values32 = [
  0x00000000l; 0x80000000l; 0x00000001l; 0x80000001l;
  0x007fffffl; 0x807fffffl; 0x00800000l; 0x80800000l;
  0x3f000000l; 0xbf000000l; 0x3f800000l; 0xbf800000l;
  0x7f7fffffl; 0xff7fffffl; 0x7f800000l; 0xff800000l;
  0x7f800001l; 0xff800001l; 0x7fc00000l; 0xffc00000l;
  0x7fc12345l; 0xffc12345l
]

let () =
  List.iter (fun x -> List.iter (fun y ->
    Printf.printf "64 %016Lx %016Lx %s\n" x y
      (tag (Floats.Float.compare (f64 x) (f64 y)))) values64) values64;
  List.iter (fun x -> List.iter (fun y ->
    Printf.printf "32 %08lx %08lx %s\n" x y
      (tag (Floats.Float32.compare (f32 x) (f32 y)))) values32) values32
