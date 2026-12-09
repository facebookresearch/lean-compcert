(* Clflags for csyntax2sexp-lgpl.

   Our own module (compcertlean), written for the licence-clean exporter
   It replaces CompCert's
   driver/Clflags.ml, which is under the INRIA non-commercial licence only and
   was not consulted: the variable names below are those read by the
   LGPL-licensed modules linked into the exporter (cfrontend/C2C.ml,
   cparser/{Checks,StructPassing,Unblock}.ml, common/Sections.ml), found at
   their use sites; the defaults are those of `csyntax2sexp-x86` as observed
   on its outputs (compcert-port/tools/build-csyntax2sexp-lgpl.sh).

   Variables marked "unobservable" only feed C2C's per-symbol information
   (C2C.decl_atom: sections, GOT access, small data), which the s-expression
   printer never reads. *)

(* Language support options (-f<name> / -fno-<name>, -fall, -fnone), in the
   order of `csyntax2sexp-x86 -help`. *)
let option_flongdouble = ref false          (* 'long double' as 'double' *)
let option_fstruct_passing = ref true       (* struct/union by value; the exporter's default *)
let option_fvararg_calls = ref true         (* calls to and definitions of variadic functions *)
let option_funprototyped = ref true         (* calls to unprototyped functions *)
let option_funstructured_switch = ref false (* cparser/SwitchNorm in full mode *)
let option_fpacked_structs = ref false      (* __attribute__((packed)) (cparser/PackedStructs) *)
let option_finline_asm = ref false          (* asm statements (rejected by this exporter anyway) *)

(* The exporter prints programs for CompCert C's semantics, as `ccomp -interp`:
   printf-like calls become builtins, structs are passed by reference
   (cparser/StructPassing).  `-native-calls` turns it off. *)
let option_interp = ref true

(* No debug information is ever produced. *)
let option_g = ref false

(* Warning for non-linearizable conditions (cparser/Checks); not an
   optimisation level of this tool. *)
let option_Obranchless = ref false

(* The name of the entry point, printed as `(main ...)`. *)
let main_function_name = ref "main"

(* Unobservable in the output (see above). *)
let option_fcommon = ref true
let option_fpic = ref false
let option_fpie = ref false
let option_small_data = ref 0
let option_small_const = ref 0
