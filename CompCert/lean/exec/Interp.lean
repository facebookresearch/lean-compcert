import CompCert.cfrontend.Cexec
import CompCert.lean.exec.CFormat
import CompCert.lean.exec.PrintCsyntax
import CompCert.lean.exec.StateEq

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: a port of
the OCaml reference interpreter `driver/Interp.ml` (OCaml, not a Rocq file); it runs the proved
`Cexec` step function. Untrusted driver code, outside the theorem. -/

/-!
# Port of `driver/Interp.ml`

The unverified driver around `Cexec`: it picks a schedule among the reducts,
prints the observable events, realises the external world, implements the two
oracles that `Cexec.v` leaves abstract (`do_external_function` and
`do_inline_assembly`), and diagnoses stuck states.

Differences from the OCaml driver, all on the *unverified* side:

* `Interp.ml` prints as it goes, from inside `do_external_function`; `Cexec`'s
  oracle is pure here, so the driver accumulates the text and the driver's
  caller prints it.  The accumulator is a `Fmt.State`, OCaml's `std_formatter`
  after `pp_set_max_indent 30` and `pp_set_max_boxes 10`: every printer below
  emits the token stream of its `fprintf`, and `CompCert/lean/exec/Format.lean`
  lays it out.  Program output goes through the same formatter, as
  `Format.print_string` does, which is why it affects where the diagnostics
  wrap.
* In `Mode.All`, `Interp.ml` exits as soon as one schedule goes wrong; we stop
  the exploration there too, but report instead of exiting.
-/

namespace CompCert
namespace Interp

open PrintCsyntax

/-- `Interp.ml`'s exploration mode. -/
inductive Mode where
  | First   -- follow the first reduct
  | Random  -- follow a pseudo-random reduct
  | All     -- explore every reachable state
  deriving Repr, DecidableEq, Inhabited

/-! ## Reading C strings out of memory -/

partial def extractStringAux (m : Mem.mem) (b : Values.block) (ofs : Int) (acc : String) : Option String :=
  match Mem.load .Mint8unsigned m b ofs with
  | some (.Vint n) =>
      if n == 0 then some acc
      else extractStringAux m b (ofs + 1) (acc.push (Char.ofNat n.toNat))
  | _ => none

def extractString (m : Mem.mem) (b : Values.block) (ofs : Ptrofs) : Option String :=
  extractStringAux m b (Ptrofs.unsigned ofs) ""

/-! ## `printf`

`Interp.ml` splits a format string with the regexp

```
\(%[-+0# ]*[0-9]*\(\.[0-9]*\)?\)\(\|[lhjztL]\|hh\|ll\)\([aAcdeEfgGinopsuxX%]\)
```

whose groups are (1) the flags, width and precision, (3) the length modifier
and (4) the conversion.  `matchConversion` below is that regexp, matched at one
position; `doPrintf` is `Str.search_forward`'s left-to-right scan. -/

private def isConvChar (c : Char) : Bool := "aAcdeEfgGinopsuxX%".toList.contains c
private def isLengthChar (c : Char) : Bool := "lhjztL".toList.contains c
private def isFlagChar (c : Char) : Bool := "-+0# ".toList.contains c

/-- Match one conversion at the head of `cs`, returning groups 1, 3 and 4 and
    the rest of the format.  The length modifier alternatives are tried in the
    order `Str` tries them: empty, one letter, `hh`, `ll`. -/
def matchConversion : List Char → Option (String × String × Char × List Char)
  | '%' :: rest =>
      let (flags, r1) := rest.span isFlagChar
      let (wid, r2) := r1.span Char.isDigit
      let (prec, r3) := match r2 with
                        | '.' :: r => let (d, r') := r.span Char.isDigit; ('.' :: d, r')
                        | r => ([], r)
      let group1 := String.ofList ('%' :: (flags ++ wid ++ prec))
      match r3 with
      | c1 :: r =>
          if isConvChar c1 then some (group1, "", c1, r)
          else match r with
               | c2 :: r' =>
                   if isLengthChar c1 && isConvChar c2 then
                     some (group1, String.singleton c1, c2, r')
                   else if (c1 == 'h' && c2 == 'h') || (c1 == 'l' && c2 == 'l') then
                     match r' with
                     | c3 :: r'' =>
                         if isConvChar c3 then
                           some (group1, String.ofList [c1, c2], c3, r'')
                         else none
                     | [] => none
                   else none
               | [] => none
      | [] => none
  | _ => none

private def isIntConv (c : Char) : Bool := "diuoxXc".toList.contains c
private def isIntLength (s : String) : Bool :=
  s == "" || s == "h" || s == "hh" || s == "l" || s == "z" || s == "t"
private def isLongLength (s : String) : Bool := s == "ll" || s == "j"
private def isFloatConv (c : Char) : Bool := "feEgGa".toList.contains c

/-- `Interp.ml`'s `format_value`: one conversion, given its flags, its length
    modifier, its conversion character and the argument.  The error messages
    (including the one missing its closing `>`) are CompCert's. -/
def formatValue (m : Mem.mem) (flags : String) (length : String) (conv : Char) (v : Values.val) : String :=
  if isIntConv conv && isIntLength length then
    match v with
    | .Vint i => CFormat.formatInt32 (flags.push conv) i
    | _ => "<int argument expected>"
  else if isIntConv conv && conv != 'c' && isLongLength length then
    match v with
    | .Vlong i => CFormat.formatInt64 (flags.push conv) i
    | _ => "<long long argument expected"
  else if isFloatConv conv && (length == "" || length == "l") then
    match v with
    | .Vfloat f => CFormat.formatFloatSpec (flags.push conv) f
    | _ => if length == "" then "<float argument expected" else "<unrecognized format>"
  else if conv == 's' && length == "" then
    match v with
    | .Vptr b ofs => (extractString m b ofs).getD "<bad string>"
    | _ => "<pointer argument expected>"
  else if conv == 'p' && length == "" then
    match v with
    | .Vptr b ofs => "<" ++ toString b ++ plusInt (camlint (Ptrofs.unsigned ofs)) ++ ">"
    | .Vint i => CFormat.formatInt32 (flags ++ "x") i
    | _ => "<int or pointer argument expected>"
  else "<unrecognized format>"

/-- `Interp.ml`'s `do_printf`: expand a format string against the arguments. -/
partial def doPrintfAux (m : Mem.mem) (cs : List Char) (args : List Values.val) (acc : String) : String :=
  match cs with
  | [] => acc
  | c :: rest =>
      match matchConversion cs with
      | none => doPrintfAux m rest args (acc.push c)
      | some (flags, length, conv, rest') =>
          if conv == '%' then doPrintfAux m rest' args (acc.push '%')
          else
            match args with
            | [] => doPrintfAux m rest' [] (acc ++ "<missing argument>")
            | a :: args' => doPrintfAux m rest' args' (acc ++ formatValue m flags length conv a)

def doPrintf (m : Mem.mem) (fmt : String) (args : List Values.val) : String :=
  doPrintfAux m fmt.toList args ""

/-! ## The external-call oracles -/

/-- Like `eventval_of_val`, but accepts static globals too. -/
def convertExternalArg (ge : Csem.genv) (v : Values.val) : Option Events.eventval :=
  match v with
  | .Vint i => some (.EVint i)
  | .Vfloat f => some (.EVfloat f)
  | .Vsingle f => some (.EVsingle f)
  | .Vlong n => some (.EVlong n)
  | .Vptr b ofs => (Globalenvs.Genv.invert_symbol ge.genv_genv b).map (fun id => .EVptr_global id ofs)
  | _ => none

def convertExternalArgs (ge : Csem.genv) (vl : List Values.val) : Option (List Events.eventval) :=
  vl.foldr (fun v acc => match convertExternalArg ge v, acc with
                         | some e, some l => some (e :: l)
                         | _, _ => none) (some [])

def doInlineAssembly (_txt : String) (_sg : AST.signature) (_ge : Csem.genv) (_w : Determinism.world)
    (_args : List Values.val) (_m : Mem.mem) : Option (Determinism.world × Events.trace × Values.val × Mem.mem) := none

/-! ## The external world

`Interp.ml` builds an infinite world with `lazy`; here `partial def` plays the
same role -- `World` is an inductive, so a genuinely infinite element cannot be
built by structural recursion. -/

partial def mkWorld (E : ExecCtx) (m : Mem.mem) : Determinism.world :=
  .World
    (fun _ _ => none)
    (fun chunk id ofs =>
      match Globalenvs.Genv.find_symbol E.ge.genv_genv id with
      | none => none
      | some b =>
          match Mem.load chunk m b (Ptrofs.unsigned ofs) with
          | none => none
          | some v =>
              match Cexec.eventval_of_val E v (AST.type_of_chunk chunk) with
              | none => none
              | some ev => some (ev, mkWorld E m))
    (fun chunk id ofs ev =>
      match Globalenvs.Genv.find_symbol E.ge.genv_genv id with
      | none => none
      | some b =>
          match Cexec.val_of_eventval E ev (AST.type_of_chunk chunk) with
          | none => none
          | some v =>
              match Mem.store chunk m b (Ptrofs.unsigned ofs) v with
              | none => none
              | some m' => some (mkWorld E m')
    )

/-! ## Printing events -/

/-- `PrintAST.name_of_chunk`. -/
def nameOfChunk : AST.memory_chunk → String
  | .Mbool => "bool"
  | .Mint8signed => "int8s" | .Mint8unsigned => "int8u"
  | .Mint16signed => "int16s" | .Mint16unsigned => "int16u"
  | .Mint32 => "int32" | .Mint64 => "int64"
  | .Mfloat32 => "float32" | .Mfloat64 => "float64"
  | .Many32 => "any32" | .Many64 => "any64"

/-- `Interp.ml`'s `print_eventval`. -/
def eventvalDoc (nt : NameTable) : Events.eventval → Doc → Doc
  | .EVint n, acc => str acc (toString (camlint (Wrd.unsigned n)))
  | .EVlong n, acc => str (str acc (toString (Wrd.signed n))) "LL"
  | .EVfloat f, acc => str acc (CFormat.ocamlF15 f)
  | .EVsingle f, acc => str acc (CFormat.ocamlF15 (Float32.to_double f))
  | .EVptr_global id ofs, acc => printIdOfs nt id ofs (str acc "&")

/-- `Interp.ml`'s `print_eventval_list`: `List.iter (fprintf p ",@ %a")`. -/
def eventvalListDoc (nt : NameTable) : List Events.eventval → Doc → Doc
  | [], acc => acc
  | v1 :: vl, acc =>
      vl.foldl (fun acc v => eventvalDoc nt v (sp (str acc ","))) (eventvalDoc nt v1 acc)

/-- `Interp.ml`'s `print_event`. -/
def eventDoc (nt : NameTable) : Events.event → Doc → Doc
  | .Event_syscall name args res, acc =>
      -- `"extcall %s(%a) -> %a"`
      let acc := str (str (str acc "extcall ") name) "("
      eventvalDoc nt res (str (eventvalListDoc nt args acc) ") -> ")
  | .Event_vload chunk id ofs res, acc =>
      -- `"volatile load %s[&%s%+ld] -> %a"`
      let acc := str (str (str acc "volatile load ") (nameOfChunk chunk)) "[&"
      let acc := str (str (str acc (nt.externAtom id))
                          (plusInt (camlint (Ptrofs.unsigned ofs)))) "] -> "
      eventvalDoc nt res acc
  | .Event_vstore chunk id ofs arg, acc =>
      -- `"volatile store %s[&%s%+ld] <- %a"`
      let acc := str (str (str acc "volatile store ") (nameOfChunk chunk)) "[&"
      let acc := str (str (str acc (nt.externAtom id))
                          (plusInt (camlint (Ptrofs.unsigned ofs)))) "] <- "
      eventvalDoc nt arg acc
  | .Event_annot text args, acc =>
      -- `"annotation \"%s\" %a"`
      eventvalListDoc nt args (str (str (str acc "annotation \"") text) "\" ")

/-- An event on one line, for the driver's own reports (the built-in
    examples), where the layout does not matter. -/
def stringOfEvent (nt : NameTable) (ev : Events.event) : String :=
  Fmt.renderOneLine (eventDoc nt ev #[])

/-! ## The driver context -/

/-- Everything `Interp.ml` carries around as globals: the program after
    `fixup_main`, the atom table, the execution context (global environment
    plus oracles) and the verbosity. -/
structure DriverCtx where
  prog : Csyntax.program
  names : NameTable
  E : ExecCtx
  /-- `Interp.ml`'s `trace`: 0 quiet, 1 events, 2 full trace. -/
  trace : Nat := 1
  /-- `Interp.ml`'s `-canonical-trace`: print with an unbounded margin and no
      box limit, so that nothing is wrapped and nothing is elided. -/
  canonical : Bool := false

/-! ## Printing states -/

/-- `Interp.ml`'s `name_of_function`, which recovers the name of the function a
    state is in.

`Interp.ml` compares with OCaml's `==`, i.e. *physical* equality, so it tells
two syntactically identical functions apart.  Lean has no dependable
equivalent: the compiler may share structurally equal immutable values, and it
does — two separately written records with the same fields can end up at the
same address, so `ptrAddrUnsafe` answers `true` for definitions that are
genuinely distinct.  We therefore compare structurally, and
`test/regression/parsing.c` is the witness of what that costs: `void krf(a) int
a; {…}` in K&R style and `void krg(int a) {…}` prototyped elaborate to the same
`Csyntax.function`, so a state inside `krg` is reported as being inside `krf`.
The printed name is wrong; nothing else is. -/
def nameOfFunction (D : DriverCtx) (f : Csyntax.function) : String :=
  let rec find : List (AST.ident × AST.globdef Csyntax.fundef Ctypes.type) → String
    | [] => "<unknown function>"
    | (id, .Gfun (.Internal fn')) :: rem => if f == fn' then D.names.externAtom id else find rem
    | _ :: rem => find rem
  find D.prog.prog_defs

/-- `Interp.ml`'s `name_of_fundef`. -/
def nameOfFundef (D : DriverCtx) (fd : Csyntax.fundef) : String :=
  let rec find : List (AST.ident × AST.globdef Csyntax.fundef Ctypes.type) → String
    | [] => "<unknown function>"
    | (id, .Gfun fd') :: rem => if fd == fd' then D.names.externAtom id else find rem
    | _ :: rem => find rem
  find D.prog.prog_defs

/-- A one-word summary of a state, for the driver's own reports (`Interp.ml`
    has no equivalent: it always pretty-prints). -/
def stringOfState : Csem.state → String
  | .State _ _ _ _ _ => "State"
  | .ExprState _ _ _ _ _ => "ExprState"
  | .Callstate _ args _ _ => s!"Callstate ({args.length} args)"
  | .Returnstate _ _ _ => "Returnstate"
  | .Stuckstate => "Stuckstate"

/-- `Interp.ml`'s `print_val_list`. -/
def valListDoc (pe : PrintEnv) : List Values.val → Doc → Doc
  | [], acc => acc
  | v1 :: vl, acc =>
      vl.foldl (fun acc v => printValue pe v (sp (str acc ","))) (printValue pe v1 acc)

/-- `Interp.ml`'s `print_state`.  Each case is one `fprintf`, transcribed
    directive by directive; the statement and the expression go in an
    `@[<hv 0>@]` box after a break of the enclosing box. -/
def printStateDoc (D : DriverCtx) (s : Csem.state) (acc : Doc) : Doc :=
  let pe := fun (e : Csem.env) => ({ names := D.names, ge := some D.E.ge, env := e } : PrintEnv)
  match s with
  -- `"in function %s, statement@ @[<hv 0>%a@]"`
  | .State f st _ e _ =>
      let acc := str (str (str acc "in function ") (nameOfFunction D f)) ", statement"
      cb (printStmt (pe e) st (ob (sp acc) .Hvbox 0))
  -- `"in function %s, expression@ @[<hv 0>%a@]"`
  | .ExprState f r _ e _ =>
      let acc := str (str (str acc "in function ") (nameOfFunction D f)) ", expression"
      cb (printExpr (pe e) r (ob (sp acc) .Hvbox 0))
  -- `"calling@ @[<hov 2>%s(%a)@]"`
  | .Callstate fd args _ _ =>
      let acc := str (str (ob (sp (str acc "calling")) .Hovbox 2) (nameOfFundef D fd)) "("
      cb (str (valListDoc (pe Maps.PTree.empty) args acc) ")")
  -- `"returning@ %a"`
  | .Returnstate res _ _ => printValue (pe Maps.PTree.empty) res (sp (str acc "returning"))
  | .Stuckstate => str acc "stuck after an undefined expression"

/-! ## Diagnosing stuck expressions -/

/-- `Interp.ml`'s `diagnose_stuck_expr`: report every subexpression that is
    itself stuck, innermost first.  Returns whether one was found and what was
    printed; `Interp.ml`'s `|||` is a *strict* disjunction, so both branches of
    a binary node are always explored. -/
partial def diagnoseStuckExpr (D : DriverCtx) (w : Determinism.world) (e : Csem.env) (m : Mem.mem)
    (k : Csem.kind) (a : Csyntax.expr) : Bool × Doc :=
  let two (k1 : Csem.kind) (a1 : Csyntax.expr) (k2 : Csem.kind) (a2 : Csyntax.expr) : Bool × Doc :=
    let (f1, t1) := diagnoseStuckExpr D w e m k1 a1
    let (f2, t2) := diagnoseStuckExpr D w e m k2 a2
    (f1 || f2, t1 ++ t2)
  let rec list : Csyntax.exprlist → Bool × Doc
    | .Enil => (false, #[])
    | .Econs a1 al =>
        let (f1, t1) := diagnoseStuckExpr D w e m .RV a1
        let (f2, t2) := list al
        (f1 || f2, t1 ++ t2)
  let (found, txt) :=
    match k, a with
    | .LV, .Ederef r _ => diagnoseStuckExpr D w e m .RV r
    | .LV, .Efield r _ _ => diagnoseStuckExpr D w e m .RV r
    | .RV, .Evalof l _ => diagnoseStuckExpr D w e m .LV l
    | .RV, .Eaddrof l _ => diagnoseStuckExpr D w e m .LV l
    | .RV, .Eunop _ r1 _ => diagnoseStuckExpr D w e m .RV r1
    | .RV, .Ebinop _ r1 r2 _ => two .RV r1 .RV r2
    | .RV, .Ecast r1 _ => diagnoseStuckExpr D w e m .RV r1
    | .RV, .Econdition r1 _ _ _ => diagnoseStuckExpr D w e m .RV r1
    | .RV, .Eassign l1 r2 _ => two .LV l1 .RV r2
    | .RV, .Eassignop _ l1 r2 _ _ => two .LV l1 .RV r2
    | .RV, .Epostincr _ l _ => diagnoseStuckExpr D w e m .LV l
    | .RV, .Ecomma r1 _ _ => diagnoseStuckExpr D w e m .RV r1
    | .RV, .Eparen r1 _ _ => diagnoseStuckExpr D w e m .RV r1
    | .RV, .Ecall r1 rargs _ =>
        let (f1, t1) := diagnoseStuckExpr D w e m .RV r1
        let (f2, t2) := list rargs
        (f1 || f2, t1 ++ t2)
    | .RV, .Ebuiltin _ _ rargs _ => list rargs
    | _, _ => (false, #[])
  if found then (true, txt)
  else
    let l := Cexec.step_expr D.E e w k a m
    if l.any (fun z => match z.2 with | .Stuckred => true | _ => false) then
      let pe : PrintEnv := { names := D.names, ge := some D.E.ge, env := e }
      -- `"@[<hov 2>Stuck subexpression:@ %a@]@."`
      let d := ob #[] .Hovbox 2
      let d := cb (printExpr pe a (sp (str d "Stuck subexpression:")))
      (true, txt ++ d.push .flushNewline)
    else (false, txt)

/-- `Interp.ml`'s `diagnose_stuck_state`. -/
def diagnoseStuckState (D : DriverCtx) (w : Determinism.world) : Csem.state → Doc
  | .ExprState _ a _ e m => (diagnoseStuckExpr D w e m .RV a).2
  | _ => #[]

/-! ## One step -/

/-- The world after a trace, i.e. `Interp.ml`'s `do_events`. -/
def doEvents (w : Determinism.world) (t : Events.trace) : Determinism.world := Cexec.worldOfTransition w t

structure StepResult where
  rule : String
  state : Csem.state
  world : Determinism.world
  trace : Events.trace
  deriving Inhabited

def memOfState : Csem.state → Option Mem.mem
  | .State _ _ _ _ m | .ExprState _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => some m
  | .Stuckstate => none

/-- Turn an `eventval` back into a value, the inverse of
    `convertExternalArg`. -/
def valOfExternalArg (ge : Csem.genv) : Events.eventval → Option Values.val
  | .EVint i => some (.Vint i)
  | .EVlong n => some (.Vlong n)
  | .EVfloat f => some (.Vfloat f)
  | .EVsingle f => some (.Vsingle f)
  | .EVptr_global id ofs => (Globalenvs.Genv.find_symbol ge.genv_genv id).map (fun b => .Vptr b ofs)

/-- What a `printf` syscall printed.

`Interp.ml` prints from inside its `do_external_function`, which it can do
because OCaml functions may have side effects.  `Cexec`'s oracle is pure and
CompCert traces record only `eventval`s, so the driver re-derives the text from
the event: the arguments are recoverable (`EVptr_global` through
`Genv.find_symbol`) and `printf` does not modify memory. -/
def renderSyscall (ge : Csem.genv) (m : Mem.mem) : Events.event → Option String
  | .Event_syscall "printf" (fmtArg :: rest) _ => do
      let .Vptr b ofs ← valOfExternalArg ge fmtArg | none
      let fmt ← extractString m b ofs
      let args ← rest.foldr (fun ev acc => do let v ← valOfExternalArg ge ev
                                              let l ← acc
                                              pure (v :: l)) (some [])
      pure (doPrintf m fmt args)
  | _ => none

/-! ## Recognising a known class of divergence from `ccomp -interp`

`Cexec`'s external-function oracle is a *pure* function, so, unlike
`Interp.ml`'s, it cannot print.  When an external call is going to be stuck the
difference shows: `ccomp` runs the oracle, prints what a `printf` would have
printed, *then* discovers the call has no observable representation.  We cannot
print from the oracle -- but we can recognise the situation from the state we
are in, and say exactly what the other tool will have printed and where, which
is what `tools/difftest.sh` then checks.  A divergence that matches no class
is a failure, so this must never become a way of tolerating a difference. -/

/-- A registered class of divergence, recognised from the stuck state. -/
structure Divergence where
  /-- The class name, as registered in `tests/divergent/README.md`. -/
  klass : String
  /-- The external function involved. -/
  fn : String
  /-- What a side-effecting oracle would have printed. -/
  predicted : String
  /-- The lines `ccomp` prints it immediately before. -/
  before : List String

/-- The name `PrintAST`/`print_event` would use for an external function. -/
def externalName : AST.external_function → String
  | .EF_external name _ | .EF_builtin name _ | .EF_runtime name _ => name
  | .EF_vload _ => "volatile load" | .EF_vstore _ => "volatile store"
  | .EF_malloc => "malloc" | .EF_free => "free"
  | .EF_memcpy _ _ => "memcpy"
  | .EF_annot _ text _ | .EF_annot_val _ text _ => text
  | .EF_inline_asm text _ _ => text
  | .EF_debug _ _ _ => "debug"

/-- What `Interp.ml`'s `do_external_function` prints before it fails: the
    `printf` oracle formats and prints, and only then converts its arguments to
    `eventval`s.  Every other external is silent. -/
def predictedExternalOutput (m : Mem.mem) (name : String) (vargs : List Values.val) : String :=
  match name, vargs with
  | "printf", .Vptr b ofs :: rest =>
      match extractString m b ofs with
      | some fmt => doPrintf m fmt rest
      | none => ""
  | _, _ => ""

def exprlistToList : Csyntax.exprlist → List Csyntax.expr
  | .Enil => []
  | .Econs a l => a :: exprlistToList l

/-- The immediate subexpressions of an expression. -/
def subExprs : Csyntax.expr → List Csyntax.expr
  | .Eval _ _ | .Evar _ _ | .Eloc _ _ _ _ | .Esizeof _ _ | .Ealignof _ _ => []
  | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _
  | .Ecast l _ | .Epostincr _ l _ | .Eparen l _ _ => [l]
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
  | .Ecomma a b _ | .Eassignop _ a b _ _ => [a, b]
  | .Econdition a b c _ => [a, b, c]
  | .Ecall f args _ => f :: exprlistToList args
  | .Ebuiltin _ _ args _ => exprlistToList args

/-- The external call an expression is stuck on, when the reason is that its
    arguments have no `eventval` representation -- CompCert's trace can only
    carry `EVptr_global`, so a pointer into the stack or the heap, which no
    global symbol names, makes the call unrepresentable. -/
partial def findStuckExternal (D : DriverCtx) (w : Determinism.world) (m : Mem.mem) (a : Csyntax.expr) :
    Option (AST.external_function × List Values.val) :=
  let here : Option (AST.external_function × List Values.val) :=
    match a with
    | .Ebuiltin ef tyargs rargs _ =>
        match Cexec.is_val_list rargs with
        | none => none
        | some vtl =>
            match Cexec.sem_cast_arguments vtl tyargs m with
            | none => none
            | some vargs =>
                if (Cexec.do_external D.E ef w vargs m).isNone
                   && (convertExternalArgs D.E.ge vargs).isNone
                then some (ef, vargs) else none
    | _ => none
  match here with
  | some r => some r
  | none => (subExprs a).findSome? (findStuckExternal D w m)

/-- Classify a stuck state.  Both shapes an external call can be stuck in are
    covered: as an `Ebuiltin` inside an expression (which is what a call to a
    variadic external such as `printf` becomes), and as a `Callstate` on an
    `External` fundef.  They differ in *where* the other tool prints: only the
    expression shape is re-run by `diagnose_stuck_expr`, and so prints twice. -/
def classifyStuck (D : DriverCtx) (w : Determinism.world) : Csem.state → Option Divergence
  | .ExprState _ a _ _ m =>
      (findStuckExternal D w m a).map fun (ef, vargs) =>
        { klass := "unrepresentable-external-arg"
          fn := externalName ef
          predicted := predictedExternalOutput m (externalName ef) vargs
          before := ["stuck-state", "stuck-subexpression"] }
  | .Callstate (.External ef _ _ _) vargs _ m =>
      if (Cexec.do_external D.E ef w vargs m).isNone
         && (convertExternalArgs D.E.ge vargs).isNone then
        some { klass := "unrepresentable-external-arg"
               fn := externalName ef
               predicted := predictedExternalOutput m (externalName ef) vargs
               before := ["stuck-state"] }
      else none
  | _ => none

/-- A C string literal on one line, for the machine-readable report. -/
def cEscape (s : String) : String :=
  let hex := fun (n : Nat) =>
    let d := "0123456789abcdef".toList
    [d[(n / 16) % 16]!, d[n % 16]!]
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else if c.toNat ≥ 32 && c.toNat < 127 then [c]
    else ['\\', 'x'] ++ hex (c.toNat % 256)) ++ "\""

/-- The block `interp -divergence-report` writes on standard error. -/
def divergenceReport (d : Divergence) : String :=
  s!"DIVERGENCE-CLASS {d.klass}\n\
     DIVERGENCE-FN {d.fn}\n\
     DIVERGENCE-PREDICTED-OUTPUT {cEscape d.predicted}\n\
     DIVERGENCE-PREDICTED-BEFORE {" ".intercalate d.before}"

/-- What `Interp.ml`'s `do_step` returns. -/
inductive StepOutcome where
  | Terminated (code : I32)
  | Stuck (divergence : Option Divergence)
  | Next (succs : List StepResult)

/-- `Interp.ml`'s `do_step`: the successors of a state, and everything the
    OCaml driver would have printed on the way -- the text of the `printf`
    calls performed while enumerating the reducts, then one banner per
    observable event, then, if the state is stuck, the diagnostics. -/
def doStepPrinting (D : DriverCtx) (time : Nat) (s : Csem.state) (w : Determinism.world) (f : Fmt.State) :
    StepOutcome × Fmt.State :=
  match Cexec.at_final_state s with
  | some r =>
      -- `"Time %d: program terminated (exit code = %ld)@."`
      let d := if D.trace ≥ 1 then
          let d := str (str (str #[] "Time ") (toString time))
                       ": program terminated (exit code = "
          (str (str d (toString (Wrd.signed r))) ")").push .flushNewline
        else #[]
      (.Terminated r, Fmt.render f d)
  | none =>
      let l := Cexec.do_step D.E w s
      let succs := l.map fun tr =>
        match tr with
        | .TR r t s' => { rule := r, state := s', world := doEvents w t, trace := t : StepResult }
      -- `do_external_function` printed while `Cexec.do_step` enumerated the
      -- reducts, with `Format.print_string`: the text goes through the *same*
      -- formatter, so it eats into the space left on the line.
      let printed := succs.foldl (fun acc r =>
        match memOfState r.state with
        | some m => r.trace.foldl (fun o ev =>
            match renderSyscall D.E.ge m ev with
            | some t => o.push (.str t)
            | none => o) acc
        | none => acc) (#[] : Doc)
      if succs.isEmpty || succs.any (fun r => match r.state with
                                              | .Stuckstate => true | _ => false) then
        -- `pp_set_max_boxes p 1000` then
        -- `"@[<hov 2>Stuck state: %a@]@."`, the diagnosis, `"ERROR: ...@."`
        let d := (printed.push (.setMaxBoxes (if D.canonical then Fmt.ocamlMaxInt else 1000))).push
                   (.openBox .Hovbox 2)
        let d := (cb (printStateDoc D s (str d "Stuck state: "))).push .flushNewline
        let d := (str (d ++ diagnoseStuckState D w s) "ERROR: Undefined behavior").push
                   .flushNewline
        (.Stuck (classifyStuck D w s), Fmt.render f d)
      else
        -- ... and then `do_events` printed one banner per event:
        -- `"@[<hov 2>Time %d: observable event:@ %a@]@."`
        let banners := if D.trace ≥ 1 then
            succs.foldl (fun acc r =>
              r.trace.foldl (fun o ev =>
                let o := str (str (ob o .Hovbox 2) "Time ") (toString time)
                let o := sp (str o ": observable event:")
                (cb (eventDoc D.names ev o)).push .flushNewline) acc) printed
          else printed
        (.Next succs, Fmt.render f banners)

/-! ## Exploring one execution -/

/-- A very small linear congruential generator, so that `Random` mode does not
    need `IO`. -/
def nextRand (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

/-- Result of a whole run. -/
inductive RunResult where
  | Terminated (code : I32) (steps : Nat)
  | Stuck (steps : Nat) (state : Csem.state)
  | OutOfFuel (steps : Nat)
  /-- `Mode.All`: how many generations, how many distinct states, and whether
      one schedule went wrong. -/
  | Explored (generations : Nat) (states : Nat) (stuck : Bool)
  deriving Inhabited

/-- What a run produced: its verdict, the observable events on the schedule
    that was followed, the reduction rules, and the text `ccomp` would have
    written on standard output. -/
structure RunOutput where
  result : RunResult
  events : List Events.event
  rules : List String
  output : String
  /-- The class of divergence from `ccomp -interp` the run ran into, if the
      driver recognised one. -/
  divergence : Option Divergence := none
  deriving Inhabited

/-- `Interp.ml`'s `explore_one`.  The formatter state is threaded through, and
    flushed at the end the way OCaml's `at_exit` handler flushes
    `std_formatter`. -/
partial def exploreOne (D : DriverCtx) (mode : Mode) (fuel : Nat) (s0 : Csem.state) (w0 : Determinism.world)
    (f0 : Fmt.State) : RunOutput :=
  let done (r : RunResult) (evs : List Events.event) (rules : List String) (f : Fmt.State)
      (d : Option Divergence) : RunOutput :=
    { result := r, events := evs.reverse, rules := rules.reverse,
      output := (Fmt.printFlush f).out, divergence := d }
  let rec go (fuel n seed : Nat) (s : Csem.state) (w : Determinism.world)
      (evs : List Events.event) (rules : List String) (f : Fmt.State) : RunOutput :=
    match fuel with
    | 0 => done (.OutOfFuel n) evs rules f none
    | fuel + 1 =>
        -- `explore_one` prints the state *before* stepping, and the rule after
        -- choosing the reduct, so both interleave with what the program and
        -- `do_events` print from inside `do_step`.
        -- `"@[<hov 2>Time %d:@ %a@]@."`
        let f := if D.trace ≥ 2 then
            let d := str (str (ob #[] .Hovbox 2) "Time ") (toString n)
            Fmt.render f ((cb (printStateDoc D s (sp (str d ":")))).push .flushNewline)
          else f
        let (outcome, f) := doStepPrinting D n s w f
        match outcome with
        | .Terminated r => done (.Terminated r n) evs rules f none
        | .Stuck d => done (.Stuck n s) evs rules f d
        | .Next succs =>
            let seed' := nextRand seed
            let i := match mode with
                     | .First | .All => 0
                     | .Random => seed' % succs.length
            let r := succs[i]!
            -- `"--[%s]-->@."`
            let f := if D.trace ≥ 2 then
                Fmt.render f #[.str "--[", .str r.rule, .str "]-->", .flushNewline]
              else f
            go fuel (n + 1) seed' r.state r.world (r.trace.reverse ++ evs) (r.rule :: rules) f
  go fuel 0 12345 s0 w0 [] [] f0

/-! ## Exploring every execution -/

/-- `Interp.ml`'s `explore_all`: breadth-first over all the schedules the
    unspecified evaluation order allows, deduplicating states.  CompCert dedups
    within one generation only (its `seen` map is local to `explore_all`); we do
    the same, and keep a second, global list purely to report how many distinct
    states the program has. -/
partial def exploreAll (D : DriverCtx) (fuel : Nat) (s0 : Csem.state) (w0 : Determinism.world)
    (f0 : Fmt.State) : RunOutput :=
  let rec addSeen (seen : List Csem.state) (s : Csem.state) : List Csem.state :=
    if seen.any (fun s' => stateBeq s s') then seen else s :: seen
  let rec generation (time : Nat) (states : List (Csem.state × Determinism.world))
      (nextStates : List (Csem.state × Determinism.world)) (seen : List Csem.state) (f : Fmt.State) :
      List (Csem.state × Determinism.world) × Fmt.State × Option (Option Divergence) :=
    match states with
    | [] => (nextStates.reverse, f, none)
    | (s, w) :: rest =>
        let (outcome, f) := doStepPrinting D time s w f
        match outcome with
        | .Stuck d => (nextStates.reverse, f, some d)
        | .Terminated _ => generation time rest nextStates seen f
        | .Next succs =>
            let (nextStates, seen) := succs.foldl (fun (ns, seen) r =>
              if seen.any (fun s' => stateBeq r.state s') then (ns, seen)
              else ((r.state, r.world) :: ns, r.state :: seen)) (nextStates, seen)
            generation time rest nextStates seen f
  let rec loop (fuel time : Nat) (states : List (Csem.state × Determinism.world)) (all : List Csem.state)
      (f : Fmt.State) : RunOutput :=
    let done (g : Nat) (n : Nat) (stuck : Bool) (f : Fmt.State)
        (d : Option Divergence) : RunOutput :=
      { result := .Explored g n stuck, events := [], rules := [],
        output := (Fmt.printFlush f).out, divergence := d }
    match fuel with
    | 0 => done time all.length false f none
    | fuel + 1 =>
        let (next, f, stuck) := generation time states [] [] f
        let all := next.foldl (fun a (s, _) => addSeen a s) all
        if let some d := stuck then done (time + 1) all.length true f d
        else if next.isEmpty then done (time + 1) all.length false f none
        else loop fuel (time + 1) next all f
  loop fuel 0 [(s0, w0)] [s0] f0

/-! ## Massaging the program to get a suitable `main` -/

/-- `Interp.ml`'s `find_main_function`. -/
def findMainFunction (name : AST.ident) : List (AST.ident × AST.globdef Csyntax.fundef Ctypes.type) → Option Csyntax.fundef
  | [] => none
  | (id, .Gfun fd) :: gdl => if id == name then some fd else findMainFunction name gdl
  | (_, .Gvar _) :: gdl => findMainFunction name gdl

/-- `Interp.ml`'s `change_main_function`.  The wrapper is *prepended*, which
    shifts every global block by one -- as it does in `ccomp`. -/
def changeMainFunction (p : Csyntax.program) (newMainId : AST.ident) (fn : Csyntax.function) :
    Csyntax.program :=
  { p with prog_main := newMainId,
           prog_defs := (newMainId, .Gfun (.Internal fn)) :: p.prog_defs }

/-- `Interp.ml`'s `call_main3_function`: `return main(0, 0);`. -/
def callMain3Function (mainId : AST.ident) (mainTy : Ctypes.type) : Csyntax.function :=
  let mainVar := Csyntax.expr.Evalof (.Evar mainId mainTy) mainTy
  let arg1 := Csyntax.expr.Eval (.Vint 0) Ctypes.type_int32s
  { fn_return := Ctypes.type_int32s, fn_callconv := AST.cc_default, fn_params := [], fn_vars := [],
    fn_body := .Sreturn (some (.Ecall mainVar (.Econs arg1 (.Econs arg1 .Enil)) Ctypes.type_int32s)) }

/-- `Interp.ml`'s `call_other_main_function`: `main(); return 0;`. -/
def callOtherMainFunction (mainId : AST.ident) (mainTy mainTyRes : Ctypes.type) : Csyntax.function :=
  let mainVar := Csyntax.expr.Evalof (.Evar mainId mainTy) mainTy
  { fn_return := Ctypes.type_int32s, fn_callconv := AST.cc_default, fn_params := [], fn_vars := [],
    fn_body := .Ssequence (.Sdo (.Ecall mainVar .Enil mainTyRes))
                         (.Sreturn (some (.Eval (.Vint 0) Ctypes.type_int32s))) }

/-- A driver failure, and the stream `Interp.ml` prints it on.  Every one of
    them makes `ccomp -interp` exit with 126. -/
structure Failure where
  message : String
  onStderr : Bool := false

/-- `Interp.ml`'s `fixup_main`: accept `int main(void)` as it stands, wrap
    `main(int, char **)` and `main(void)` returning something else in a
    synthesised `%main%`, reject anything else. -/
def fixupMain (nt : NameTable) (p : Csyntax.program) :
    Except Failure (Csyntax.program × NameTable) :=
  match findMainFunction p.prog_main p.prog_defs with
  | none =>
      .error { message := s!"ERROR: no entry function {nt.externAtom p.prog_main}()",
               onStderr := true }
  | some mainFd =>
      let ty := Csyntax.type_of_fundef mainFd
      let wrap (fn : AST.ident → Ctypes.type → Csyntax.function) : Except Failure (Csyntax.program × NameTable) :=
        let id := max nt.freshIdent (p.prog_defs.foldl (fun m (i, _) => max m (i + 1)) 1)
        .ok (changeMainFunction p id (fn p.prog_main ty), nt.add id "%main%")
      match ty with
      | .Tfunction [] (.Tint .I32 .Signed _) _ => .ok (p, nt)
      | .Tfunction [.Tint _ _ _, .Tpointer (.Tpointer (.Tint .I8 _ _) _) _] (.Tint _ _ _) _ =>
          wrap callMain3Function
      | .Tfunction [] tyRes _ => wrap (fun id t => callOtherMainFunction id t tyRes)
      | _ =>
          .error { message := s!"ERROR: wrong type for entry function \
                                 {nt.externAtom p.prog_main}()", onStderr := true }

/-! ## Entry point -/

/-- Build the execution context for a program, with the `printf` oracle. -/
def mkExecCtx (ge : Csem.genv) : ExecCtx :=
  { ge := ge
    do_external_function := fun name _sg ge' w args m =>
      match name, args with
      | "printf", .Vptr b ofs :: args' =>
          match extractString m b ofs with
          | none => none
          | some fmt =>
              let text := doPrintf m fmt args'
              let len := Wrd.repr 32 (text.length : Int)
              match convertExternalArgs ge' args with
              | none => none
              | some eargs => some (w, [.Event_syscall name eargs (.EVint len)], .Vint len, m)
      | _, _ => none
    do_inline_assembly := doInlineAssembly }

/-- `Interp.ml`'s `world_program`: the variant of the program used to build the
    external world.  Volatile variables become non-volatile so that the world
    can actually read and write them (a volatile global only gets `Nonempty`
    permission in the real memory); every other variable loses its initialiser
    so that world accesses to it simply fail. -/
def worldProgram (p : Csyntax.program) : Csyntax.program :=
  { p with prog_defs := p.prog_defs.map fun (id, gd) =>
      match gd with
      | .Gvar gv =>
          if gv.gvar_volatile then
            (id, .Gvar { gv with gvar_readonly := false, gvar_volatile := false })
          else (id, .Gvar { gv with gvar_init := [] })
      | .Gfun _ => (id, gd) }

/-- `Interp.ml`'s `execute`: fix up `main`, build the world, build the initial
    state, explore. -/
def runNamed (p : Csyntax.program) (names : NameTable) (mode : Mode := .First)
    (fuel : Nat := 100000000) (trace : Nat := 1) (canonical : Bool := false) :
    Except Failure RunOutput := do
  let (prog1, names) ← fixupMain names p
  let wprog := worldProgram prog1
  let wge := Csem.globalenv wprog
  let some wm := Globalenvs.Genv.init_mem (Ctypes.program_of_program wprog)
    | .error { message := "ERROR: World memory state undefined" }
  let some (ge, s0) := Cexec.do_initial_state prog1
    | .error { message := "ERROR: Initial state undefined" }
  let D : DriverCtx := { prog := prog1, names := names, E := mkExecCtx ge, trace := trace,
                         canonical := canonical }
  let w0 := mkWorld (mkExecCtx wge) wm
  let f0 := if canonical then Fmt.canonicalState else Fmt.stockState
  match mode with
  | .All => return exploreAll D fuel s0 w0 f0
  | _ => return exploreOne D mode fuel s0 w0 f0

/-- Run a program that carries no name table (the built-in examples). -/
def run (p : Csyntax.program) (mode : Mode := .First) (fuel : Nat := 100000000)
    (trace : Nat := 0) : Except Failure RunOutput :=
  runNamed p (NameTable.ofList []) mode fuel trace

end Interp
end CompCert
