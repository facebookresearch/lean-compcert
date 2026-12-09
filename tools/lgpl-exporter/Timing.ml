(* Timing stubs for csyntax2sexp-lgpl.

   Our own module (compcertlean): cparser/Parse.ml (LGPL) wraps its phases in
   `Timing.time name f x` and `Timing.time2 name f x y`.  This exporter does
   not measure anything: both just apply the function. *)

let time (_name : string) f x = f x
let time2 (_name : string) f x y = f x y
