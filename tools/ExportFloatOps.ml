(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Differential oracle for the float operations of the Lean port that compute
   through Lean's native Float/Float32 (CompCert/lib/Floats.lean: add, sub,
   mul, div, sqrt, the integer-to-float conversions at both widths, the
   single <-> double conversions), plus the bit-level ones (neg, abs,
   float-to-integer conversions), against CompCert 3.17's extracted Flocq
   (Floats.Float, Floats.Float32).

   Prints one line per case: `OP ARG... RESULT`, all in hexadecimal (IEEE bit
   patterns, integers as their unsigned 32/64-bit representative, `none` for
   a conversion that fails).  tools/floatopscheck.lean recomputes every line
   with the port's CFloat/CFloat32 and compares bit for bit.  Inputs: edge
   values (signed zeros, subnormals, normal limits, infinities, quiet and
   signalling NaNs with payloads, powers of two, rounding ties) crossed with
   each other, and pseudo-random values from a fixed seed (uniform bit
   patterns and values of moderate exponent, which exercise rounding). *)
open Camlcoq
open Printf

let f64 b = Floats.Float.of_bits (Integers.Int64.repr (coqint_of_camlint64 b))
let f32 b = Floats.Float32.of_bits (Integers.Int.repr (coqint_of_camlint b))
let b64 f = Z.to_int64 (Floats.Float.to_bits f)
let b32 f = Z.to_int32 (Floats.Float32.to_bits f)
let i32 n = Integers.Int.repr (coqint_of_camlint n)
let i64 n = Integers.Int64.repr (coqint_of_camlint64 n)
let o32 = function None -> "none" | Some n -> sprintf "%08lx" (Z.to_int32 n)
let o64 = function None -> "none" | Some n -> sprintf "%016Lx" (Z.to_int64 n)

let edge64 = [
  0x0000000000000000L; 0x8000000000000000L; 0x0000000000000001L; 0x8000000000000001L;
  0x000fffffffffffffL; 0x800fffffffffffffL; 0x0010000000000000L; 0x8010000000000000L;
  0x3fe0000000000000L; 0xbfe0000000000000L; 0x3ff0000000000000L; 0xbff0000000000000L;
  0x4000000000000000L; 0xc000000000000000L; 0x4008000000000000L; 0x3fd5555555555555L;
  0x3ff0000000000001L; 0x3fefffffffffffffL; 0x4340000000000000L; 0x4330000000000001L;
  0x43e0000000000000L; 0xc3e0000000000000L; 0x43f0000000000000L; 0x41dfffffffc00000L;
  0x41e0000000000000L; 0xc1e0000000200000L; 0x3810000000000000L; 0x47efffffe0000000L;
  0x36a0000000000000L; 0x7fefffffffffffffL; 0xffefffffffffffffL; 0x7fe0000000000000L;
  0x7ff0000000000000L; 0xfff0000000000000L; 0x7ff0000000000001L; 0xfff0000000000001L;
  0x7ff8000000000000L; 0xfff8000000000000L; 0x7ff8123456789abcL; 0xfff4000000000123L;
  0x0008000000000000L; 0x3ff8000000000000L; 0x4024000000000000L; 0x3fb999999999999aL
]

let edge32 = [
  0x00000000l; 0x80000000l; 0x00000001l; 0x80000001l; 0x007fffffl; 0x807fffffl;
  0x00800000l; 0x80800000l; 0x3f000000l; 0xbf000000l; 0x3f800000l; 0xbf800000l;
  0x40000000l; 0xc0000000l; 0x40400000l; 0x3eaaaaabl; 0x3f800001l; 0x3f7fffffl;
  0x4b800000l; 0x4b000001l; 0x4f000000l; 0xcf000000l; 0x5f000000l; 0x5f800000l;
  0x7f7fffffl; 0xff7fffffl; 0x7f000000l; 0x7f800000l; 0xff800000l; 0x7f800001l;
  0xff800001l; 0x7fc00000l; 0xffc00000l; 0x7fc12345l; 0xffa00123l; 0x00400000l;
  0x3fc00000l; 0x41200000l; 0x3dcccccdl
]
let edge_int64 = [
  0L; 1L; -1L; 2L; 3L; 7L; 0x7fffffffL; -0x80000000L; 0x80000000L; 0xffffffffL;
  0x1000001L; 0x1000003L; 0xffffffL; 0x20000000000001L; 0x20000000000003L;
  0x1fffffffffffffL; 0x7fffffffffffffffL; Int64.min_int; -2L; 0x8000000000000400L;
  0x8000000000000401L; 0x8000000000000c00L; 0xfffffffffffffc00L; 0xfffffffffffffbffL;
  0x4000000000000200L; 0x4000000000000201L; 0x4000008000000001L; 0x0123456789abcdefL
]

(* Fixed-seed generator (xorshift64), independent of OCaml's Random. *)
let state = ref 0x2545F4914F6CDD1DL
let next () =
  let x = !state in
  let x = Int64.logxor x (Int64.shift_left x 13) in
  let x = Int64.logxor x (Int64.shift_right_logical x 7) in
  let x = Int64.logxor x (Int64.shift_left x 17) in
  state := x; x

(* A double with exponent in [1023-40, 1023+40]: rounding happens. *)
let moderate64 () =
  let r = next () in
  let e = Int64.of_int (1023 - 40 + Int64.to_int (Int64.rem (Int64.shift_right_logical r 52) 81L)) in
  Int64.logor (Int64.logand r 0x800fffffffffffffL) (Int64.shift_left e 52)
let moderate32 () =
  let r = Int64.to_int32 (next ()) in
  let e = Int32.of_int (127 - 20 + (Int32.to_int (Int32.shift_right_logical r 23) land 0xff) mod 41) in
  Int32.logor (Int32.logand r 0x807fffffl) (Int32.shift_left e 23)

let random = 20000

let sample64 () =
  let l = ref edge64 in
  for k = 1 to random do
    l := (if k land 1 = 0 then next () else moderate64 ()) :: !l
  done; List.rev !l
let sample32 () =
  let l = ref edge32 in
  for k = 1 to random do
    l := (if k land 1 = 0 then Int64.to_int32 (next ()) else moderate32 ()) :: !l
  done; List.rev !l
let sample_int64 () =
  let l = ref edge_int64 in
  for k = 1 to random do
    let r = next () in
    (* every magnitude: shift a random pattern right by a random amount *)
    l := (if k land 1 = 0 then r else Int64.shift_right r (Int64.to_int (Int64.rem (Int64.shift_right_logical (next ()) 58) 64L))) :: !l
  done; List.rev !l

let pairs edges sample =
  (* edges x edges, then consecutive random pairs *)
  let e = List.concat_map (fun x -> List.map (fun y -> (x, y)) edges) edges in
  let rec pr = function a :: b :: r -> (a, b) :: pr r | _ -> [] in
  e @ pr sample

let () =
  let s64 = sample64 () and s32 = sample32 () and si = sample_int64 () in
  let p64 = pairs edge64 s64 and p32 = pairs edge32 s32 in
  let bin name op = List.iter (fun (x, y) ->
      printf "%s %016Lx %016Lx %016Lx\n" name x y (b64 (op (f64 x) (f64 y)))) p64 in
  let bin32 name op = List.iter (fun (x, y) ->
      printf "%s %08lx %08lx %08lx\n" name x y (b32 (op (f32 x) (f32 y)))) p32 in
  bin "add" Floats.Float.add; bin "sub" Floats.Float.sub;
  bin "mul" Floats.Float.mul; bin "div" Floats.Float.div;
  bin32 "add32" Floats.Float32.add; bin32 "sub32" Floats.Float32.sub;
  bin32 "mul32" Floats.Float32.mul; bin32 "div32" Floats.Float32.div;
  List.iter (fun x ->
      let f = f64 x in
      printf "sqrt %016Lx %016Lx\n" x (b64 (Floats.Float.sqrt f));
      printf "neg %016Lx %016Lx\n" x (b64 (Floats.Float.neg f));
      printf "abs %016Lx %016Lx\n" x (b64 (Floats.Float.abs f));
      printf "to_single %016Lx %08lx\n" x (b32 (Floats.Float.to_single f));
      printf "to_int %016Lx %s\n" x (o32 (Floats.Float.to_int f));
      printf "to_intu %016Lx %s\n" x (o32 (Floats.Float.to_intu f));
      printf "to_long %016Lx %s\n" x (o64 (Floats.Float.to_long f));
      printf "to_longu %016Lx %s\n" x (o64 (Floats.Float.to_longu f))) s64;
  List.iter (fun x ->
      let f = f32 x in
      printf "of_single %08lx %016Lx\n" x (b64 (Floats.Float.of_single f));
      printf "neg32 %08lx %08lx\n" x (b32 (Floats.Float32.neg f));
      printf "abs32 %08lx %08lx\n" x (b32 (Floats.Float32.abs f));
      printf "to_int32 %08lx %s\n" x (o32 (Floats.Float32.to_int f));
      printf "to_intu32 %08lx %s\n" x (o32 (Floats.Float32.to_intu f));
      printf "to_long32 %08lx %s\n" x (o64 (Floats.Float32.to_long f));
      printf "to_longu32 %08lx %s\n" x (o64 (Floats.Float32.to_longu f))) s32;
  (* Targeted single/double conversions: doubles whose exponent covers the
     binary32 subnormal, normal and overflow ranges (and their rounding
     boundaries), and binary32 subnormals. *)
  let conv_edges = [
    0x3ff0000010000000L; 0x3ff0000030000000L; 0x3ff0000010000001L; 0x3ff000000fffffffL;
    0x47efffffe0000000L; 0x47effffff0000000L; 0x47efffffefffffffL; 0x47f0000000000000L;
    0x3690000000000000L; 0x3690000000000001L; 0x36a8000000000000L; 0x36a0000000000000L;
    0x380fffffe0000000L; 0x380ffffff0000000L; 0x3810000000000000L; 0x37f0000000000000L;
    0xb690000000000001L; 0xc7effffff0000000L; 0x0000000000000001L; 0x8000000000000001L ] in
  let conv64 = conv_edges @ List.init random (fun _ ->
    let r = next () in
    let e = Int64.of_int (1023 - 155 + Int64.to_int (Int64.rem (Int64.shift_right_logical r 52) 285L)) in
    Int64.logor (Int64.logand r 0x800fffffffffffffL) (Int64.shift_left e 52)) in
  List.iter (fun x ->
      printf "to_single %016Lx %08lx\n" x (b32 (Floats.Float.to_single (f64 x)))) conv64;
  List.iter (fun _ ->
      let x = Int32.logand (Int64.to_int32 (next ())) 0x807fffffl in
      printf "of_single %08lx %016Lx\n" x (b64 (Floats.Float.of_single (f32 x)))) (List.init random Fun.id);
  List.iter (fun n ->
      let lo = Int64.to_int32 n in
      printf "of_int %08lx %016Lx\n" lo (b64 (Floats.Float.of_int (i32 lo)));
      printf "of_intu %08lx %016Lx\n" lo (b64 (Floats.Float.of_intu (i32 lo)));
      printf "of_long %016Lx %016Lx\n" n (b64 (Floats.Float.of_long (i64 n)));
      printf "of_longu %016Lx %016Lx\n" n (b64 (Floats.Float.of_longu (i64 n)));
      printf "of_int32 %08lx %08lx\n" lo (b32 (Floats.Float32.of_int (i32 lo)));
      printf "of_intu32 %08lx %08lx\n" lo (b32 (Floats.Float32.of_intu (i32 lo)));
      printf "of_long32 %016Lx %08lx\n" n (b32 (Floats.Float32.of_long (i64 n)));
      printf "of_longu32 %016Lx %08lx\n" n (b32 (Floats.Float32.of_longu (i64 n)))) si
