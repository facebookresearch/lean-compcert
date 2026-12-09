(* Version strings for csyntax2sexp-lgpl.

   Our own module (compcertlean).  cparser/Diagnostics.ml (LGPL) prints these
   strings in its crash report; CompCert generates its own `Version` module at
   build time (driver/, not used).  The front end linked here is CompCert's
   3.17 cparser/C2C, hence the version number. *)

let version = "3.17"
let buildnr = ""
let tag = ""
let branch = ""
