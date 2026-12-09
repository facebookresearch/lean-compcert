(* Configuration for csyntax2sexp-lgpl: the x86_64-linux target.

   Our own module (compcertlean), replacing CompCert's driver/Configuration.ml
   (INRIA non-commercial licence only, not consulted).  The two values read by
   the LGPL modules linked into the exporter are `system` (cparser/Lexer.mll)
   and `elf_target` (cfrontend/C2C.ml).  The preprocessor command is the one
   `csyntax2sexp-x86` runs with compcert-port/.lake/compcert-x86/compcert.ini
   (`prepro`, `prepro_options` of that file), observed by running it with `-v`;
   the driver (ExportSexpLgplDriver.ml) adds the remaining options. *)

let system = "linux"
let elf_target = true

let prepro = ["gcc"]
let prepro_options = ["-m64"; "-U__GNUC__"; "-U__SIZEOF_INT128__"; "-E"]
