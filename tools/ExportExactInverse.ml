(*
   Copyright (c) Meta Platforms, Inc. and affiliates.

   Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
*)

(* Differential oracle for Float{,32}.exact_inverse.

   The divisor set is exhaustive: every IEEE bit pattern accepted by
   CompCert's Bexact_inverse, for both signs.  Numerators combine semantic
   boundary cases with a deterministic pseudo-random sample.  Each line keeps
   both div and mul results, so the checker tests the CompCert theorem as well
   as the Lean implementation bit-for-bit. *)
open Camlcoq

let f64_of_bits b =
  Floats.Float.of_bits (Integers.Int64.repr (coqint_of_camlint64 b))

let f64_bits f = camlint64_of_coqint (Floats.Float.to_bits f)

let f32_of_bits b =
  Floats.Float32.of_bits (Integers.Int.repr (coqint_of_camlint b))

let f32_bits f = camlint_of_coqint (Floats.Float32.to_bits f)

let curated64 = [
  0x0000000000000000L; 0x8000000000000000L;
  0x0000000000000001L; 0x8000000000000001L;
  0x0007ffffffffffffL; 0x8007ffffffffffffL;
  0x000fffffffffffffL; 0x800fffffffffffffL;
  0x0010000000000000L; 0x8010000000000000L;
  0x0010000000000001L; 0x8010000000000001L;
  0x3fdfffffffffffffL; 0xbfdfffffffffffffL;
  0x3fe0000000000000L; 0xbfe0000000000000L;
  0x3ff0000000000000L; 0xbff0000000000000L;
  0x4000000000000000L; 0xc000000000000000L;
  0x7fefffffffffffffL; 0xffefffffffffffffL;
  0x7ff0000000000000L; 0xfff0000000000000L;
  0x7ff0000000000001L; 0xfff0000000000001L;
  0x7ff0000000012345L; 0xfff0000000012345L;
  0x7ff8000000000000L; 0xfff8000000000000L;
  0x7ff8123456789abcL; 0xfff8123456789abcL
]

let curated32 = [
  0x00000000l; 0x80000000l; 0x00000001l; 0x80000001l;
  0x003fffffl; 0x803fffffl; 0x007fffffl; 0x807fffffl;
  0x00800000l; 0x80800000l; 0x00800001l; 0x80800001l;
  0x3effffffl; 0xbeffffffl; 0x3f000000l; 0xbf000000l;
  0x3f800000l; 0xbf800000l; 0x40000000l; 0xc0000000l;
  0x7f7fffffl; 0xff7fffffl; 0x7f800000l; 0xff800000l;
  0x7f800001l; 0xff800001l; 0x7f812345l; 0xff812345l;
  0x7fc00000l; 0xffc00000l; 0x7fc12345l; 0xffc12345l
]

let rec random64 n x acc =
  if n = 0 then List.rev acc else
  let x' = Int64.add (Int64.mul x 6364136223846793005L) 1442695040888963407L in
  random64 (n - 1) x' (x' :: acc)

let rec random32 n x acc =
  if n = 0 then List.rev acc else
  let x' = Int32.add (Int32.mul x 1664525l) 1013904223l in
  random32 (n - 1) x' (x' :: acc)

let numerators64 = curated64 @ random64 32 0x243f6a8885a308d3L []
let numerators32 = curated32 @ random32 32 0x243f6a88l []

let probes64 = [
  0x0000000000000000L; 0x8000000000000000L;
  0x0000000000000001L; 0x8000000000000001L;
  0x0008000000000000L; 0x8008000000000000L;
  0x000fffffffffffffL; 0x800fffffffffffffL;
  0x0010000000000001L; 0x8010000000000001L;
  0x3ff0000000000001L; 0xbff0000000000001L;
  0x7fe0000000000000L; 0xffe0000000000000L;
  0x7fe0000000000001L; 0xffe0000000000001L;
  0x7ff0000000000000L; 0xfff0000000000000L;
  0x7ff0000000000001L; 0xfff8000000000000L
]

let probes32 = [
  0x00000000l; 0x80000000l; 0x00000001l; 0x80000001l;
  0x00400000l; 0x80400000l; 0x007fffffl; 0x807fffffl;
  0x00800001l; 0x80800001l; 0x3f800001l; 0xbf800001l;
  0x7f000000l; 0xff000000l;
  0x7f000001l; 0xff000001l; 0x7f800000l; 0xff800000l;
  0x7f800001l; 0xffc00000l
]

let probe64 b =
  match Floats.Float.exact_inverse (f64_of_bits b) with
  | None -> Printf.printf "64r %016Lx none\n" b
  | Some x -> Printf.printf "64r %016Lx some %016Lx\n" b (f64_bits x)

let probe32 b =
  match Floats.Float32.exact_inverse (f32_of_bits b) with
  | None -> Printf.printf "32r %08lx none\n" b
  | Some x -> Printf.printf "32r %08lx some %08lx\n" b (f32_bits x)

let check64 divisor_bits =
  let divisor = f64_of_bits divisor_bits in
  match Floats.Float.exact_inverse divisor with
  | None -> failwith (Printf.sprintf "expected accepted binary64 divisor %016Lx" divisor_bits)
  | Some inverse ->
      let inverse_bits = f64_bits inverse in
      List.iter (fun numerator_bits ->
        let numerator = f64_of_bits numerator_bits in
        let quotient = f64_bits (Floats.Float.div numerator divisor) in
        let product = f64_bits (Floats.Float.mul numerator inverse) in
        Printf.printf "64 %016Lx %016Lx %016Lx %016Lx %016Lx\n"
          divisor_bits inverse_bits numerator_bits quotient product)
        numerators64

let check32 divisor_bits =
  let divisor = f32_of_bits divisor_bits in
  match Floats.Float32.exact_inverse divisor with
  | None -> failwith (Printf.sprintf "expected accepted binary32 divisor %08lx" divisor_bits)
  | Some inverse ->
      let inverse_bits = f32_bits inverse in
      List.iter (fun numerator_bits ->
        let numerator = f32_of_bits numerator_bits in
        let quotient = f32_bits (Floats.Float32.div numerator divisor) in
        let product = f32_bits (Floats.Float32.mul numerator inverse) in
        Printf.printf "32 %08lx %08lx %08lx %08lx %08lx\n"
          divisor_bits inverse_bits numerator_bits quotient product)
        numerators32

let () =
  for sign = 0 to 1 do
    let sign_bits = if sign = 0 then 0L else Int64.min_int in
    for exp = 1 to 2045 do
      check64 (Int64.logor sign_bits (Int64.shift_left (Int64.of_int exp) 52))
    done
  done;
  for sign = 0 to 1 do
    let sign_bits = if sign = 0 then 0l else Int32.min_int in
    for exp = 1 to 253 do
      check32 (Int32.logor sign_bits (Int32.shift_left (Int32.of_int exp) 23))
    done
  done;
  List.iter probe64 probes64;
  List.iter probe32 probes32
