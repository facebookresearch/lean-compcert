import CompCert.cfrontend.Cexec
import CompCert.lean.exec.CFormat
import CompCert.lean.exec.Format

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: a port of
the OCaml printer `cfrontend/PrintCsyntax.ml` (OCaml, not a Rocq file). Untrusted, outside the
theorem. -/

/-!
# Port of `cfrontend/PrintCsyntax.ml`

The pretty-printer for CompCert C that `driver/Interp.ml` uses to say *where* a
program went wrong:

```
Stuck state: in function main, expression 1 / 0
Stuck subexpression: 1 / 0
```

Only the part `Interp.ml` needs is ported: expressions (with the C precedence
table of H&S 7.2), statements, type declarators, and the reduction-time forms
`<loc x+4>`, `<ptr x>`, `<undef>`.  The whole-program printer
(`print_program`, `print_globvar`, ...) is a `clightgen -dcsyntax` feature and
is not needed here.

CompCert prints through OCaml's `Format`, so the layout is part of the output.
The printers below therefore do not build strings: they emit a stream of
`Fmt.Item`s that mirrors `print_expr`/`print_stmt`'s `fprintf` format strings
directive by directive -- one `str` per literal and per conversion, one
`openBox`/`closeBox` per `@[<...>`/`@]`, one `brk` per `@ ` or `@;<n m>` --
and `CompCert/lean/exec/Format.lean` runs OCaml's line-breaking algorithm on it.
-/

namespace CompCert

/-- Camlcoq's atom table: the identifier-to-name map the `.sexp` file carries. -/
structure NameTable where
  tree : Maps.PTree String
  deriving Inhabited

namespace NameTable

def ofList (l : List (AST.ident × String)) : NameTable :=
  ⟨l.foldl (fun t (id, s) => t.set id s) Maps.PTree.empty⟩

/-- Camlcoq's `extern_atom`: the name of an identifier, or `$n` if it has none. -/
def externAtom (nt : NameTable) (id : AST.ident) : String :=
  match nt.tree.get id with
  | some s => s
  | none => s!"${id}"

/-- The first identifier not used by the program, i.e. what the next
    `intern_string` would return. -/
def freshIdent (nt : NameTable) : AST.ident :=
  nt.tree.elements.foldl (fun m (id, _) => max m (id + 1)) 1

def add (nt : NameTable) (id : AST.ident) (s : String) : NameTable := ⟨nt.tree.set id s⟩

end NameTable

namespace PrintCsyntax

/-! ## Numbers, the way `Camlcoq` prints them -/

/-- `camlint_of_coqint`: the low 32 bits, read as a signed `int32`. -/
def camlint (z : Int) : Int :=
  let n := z.emod 4294967296
  if n ≥ 2147483648 then n - 4294967296 else n

/-- OCaml's `%+ld`. -/
def plusInt (n : Int) : String := if n < 0 then toString n else "+" ++ toString n

/-- OCaml's `%S`, approximated: the escapes a C string literal can contain. -/
def ocamlString (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else [c]) ++ "\""

/-! ## Operators and type names -/

def nameUnop : Cop.unary_operation → String
  | .Onotbool => "!" | .Onotint => "~" | .Oneg => "-" | .Oabsfloat => "__builtin_fabs"

def nameBinop : Cop.binary_operation → String
  | .Oadd => "+" | .Osub => "-" | .Omul => "*" | .Odiv => "/" | .Omod => "%"
  | .Oand => "&" | .Oor => "|" | .Oxor => "^" | .Oshl => "<<" | .Oshr => ">>"
  | .Oeq => "==" | .One => "!=" | .Olt => "<" | .Ogt => ">" | .Ole => "<=" | .Oge => ">="

def nameInttype : Ctypes.intsize → Ctypes.signedness → String
  | .I8, .Signed => "signed char"
  | .I8, .Unsigned => "unsigned char"
  | .I16, .Signed => "short"
  | .I16, .Unsigned => "unsigned short"
  | .I32, .Signed => "int"
  | .I32, .Unsigned => "unsigned int"
  | .IBool, _ => "_Bool"

def nameFloattype : Ctypes.floatsize → String
  | .F32 => "float" | .F64 => "double"

def nameLongtype : Ctypes.signedness → String
  | .Signed => "long long" | .Unsigned => "unsigned long long"

def attributes (a : Ctypes.attr) : String :=
  let s1 := if a.attr_volatile then " volatile" else ""
  match a.attr_alignas with
  | none => s1
  | some l => s!" _Alignas({2 ^ l}){s1}"

def attributesSpace (a : Ctypes.attr) : String :=
  let s := attributes a
  if s.isEmpty then s else s ++ " "

def nameOptid (id : String) : String := if id.isEmpty then "" else " " ++ id

/-- `PrintCsyntax.name_cdecl`: a C declarator for `ty` around the name `id`. -/
partial def nameCdecl (nt : NameTable) (id : String) (ty : Ctypes.type) : String :=
  match ty with
  | .Tvoid => "void" ++ nameOptid id
  | .Tint sz sg a => nameInttype sz sg ++ attributes a ++ nameOptid id
  | .Tfloat sz a => nameFloattype sz ++ attributes a ++ nameOptid id
  | .Tlong sg a => nameLongtype sg ++ attributes a ++ nameOptid id
  | .Tpointer t a =>
      let id' := match t with
                 | .Tfunction _ _ _ | .Tarray _ _ _ => s!"(*{attributesSpace a}{id})"
                 | _ => s!"*{attributesSpace a}{id}"
      nameCdecl nt id' t
  | .Tarray t n _ => nameCdecl nt s!"{id}[{camlint n}]" t
  | .Tfunction args res cconv =>
      let body := if id.isEmpty then "(*)" else id
      let rec addArgs (first : Bool) : List Ctypes.type → String
        | [] => if first then (if cconv.cc_vararg.isSome then "..." else "void")
                else if cconv.cc_vararg.isSome then ", ..." else ""
        | t1 :: tl => (if first then "" else ", ") ++ nameCdecl nt "" t1 ++ addArgs false tl
      nameCdecl nt (body ++ "(" ++ (if cconv.cc_unproto then "" else addArgs true args) ++ ")") res
  | .Tstruct name a => "struct " ++ nt.externAtom name ++ attributes a ++ nameOptid id
  | .Tunion name a => "union " ++ nt.externAtom name ++ attributes a ++ nameOptid id

def nameType (nt : NameTable) (ty : Ctypes.type) : String := nameCdecl nt "" ty

/-! ## Precedence (H&S section 7.2) -/

inductive Assoc where
  | LtoR | RtoL | NA
  deriving DecidableEq

def precedence : Csyntax.expr → Nat × Assoc
  | .Eloc _ _ _ _ => (16, .NA)
  | .Evar _ _ => (16, .NA)
  | .Ederef _ _ => (15, .RtoL)
  | .Efield _ _ _ => (16, .LtoR)
  | .Eval _ _ => (16, .NA)
  | .Evalof l _ => precedence l
  | .Esizeof _ _ => (15, .RtoL)
  | .Ealignof _ _ => (15, .RtoL)
  | .Ecall _ _ _ | .Ebuiltin _ _ _ _ => (16, .LtoR)
  | .Epostincr _ _ _ => (16, .LtoR)
  | .Eunop _ _ _ => (15, .RtoL)
  | .Eaddrof _ _ => (15, .RtoL)
  | .Ecast _ _ => (14, .RtoL)
  | .Ebinop op _ _ _ =>
      match op with
      | .Omul | .Odiv | .Omod => (13, .LtoR)
      | .Oadd | .Osub => (12, .LtoR)
      | .Oshl | .Oshr => (11, .LtoR)
      | .Olt | .Ogt | .Ole | .Oge => (10, .LtoR)
      | .Oeq | .One => (9, .LtoR)
      | .Oand => (8, .LtoR)
      | .Oxor => (7, .LtoR)
      | .Oor => (6, .LtoR)
  | .Eseqand _ _ _ => (5, .LtoR)
  | .Eseqor _ _ _ => (4, .LtoR)
  | .Econdition _ _ _ _ => (3, .RtoL)
  | .Eassign _ _ _ => (2, .RtoL)
  | .Eassignop _ _ _ _ _ => (2, .RtoL)
  | .Ecomma _ _ _ => (1, .LtoR)
  | .Eparen _ _ _ => (14, .RtoL)


/-! ## Emitting a `Format` token stream

`Doc` is what a printer appends to: the `Array` of `Fmt.Item`s that
`CompCert/lean/exec/Format.lean` will render.  The helpers are named after the
format-string directives they stand for. -/

abbrev Doc := Array Fmt.Item

/-- One `pp_print_string`: a literal of the format string, or the output of
    one `%s`/`%d`/`%a` conversion. -/
def str (acc : Doc) (s : String) : Doc := acc.push (.str s)

/-- `@;<width offset>`. -/
def brk (acc : Doc) (w o : Int) : Doc := acc.push (.brk w o)

/-- `@ `, i.e. `@;<1 0>`. -/
def sp (acc : Doc) : Doc := acc.push (.brk 1 0)

/-- `@[<hov n>` and friends. -/
def ob (acc : Doc) (ty : Fmt.BoxType) (n : Int) : Doc := acc.push (.openBox ty n)

/-- `@]`. -/
def cb (acc : Doc) : Doc := acc.push .closeBox

/-! ## Printing values and pointers -/

/-- What `Interp.ml` installs in `PrintCsyntax.print_pointer_hook`: the names,
    the global environment and the local environment a block is looked up in. -/
structure PrintEnv where
  names : NameTable
  ge : Option Csem.genv := none
  env : Csem.env := Maps.PTree.empty
  deriving Inhabited

/-- `Interp.ml`'s `print_id_ofs`: `fprintf p " %s"` or `fprintf p " %s%+ld"`.
    Note the leading space, which is why the output reads `<loc a+20>`. -/
def printIdOfs (nt : NameTable) (id : AST.ident) (ofs : Ptrofs) (acc : Doc) : Doc :=
  let o := camlint (Ptrofs.unsigned ofs)
  let acc := str (str acc " ") (nt.externAtom id)
  if o == 0 then acc else str acc (plusInt o)

/-- `Interp.ml`'s `invert_local_variable`: the *last* local bound to `b`. -/
def invertLocalVariable (e : Csem.env) (b : Values.block) : Option AST.ident :=
  e.elements.foldl (fun res (id, bt) => if b == bt.1 then some id else res) none

/-- `Interp.ml`'s `print_pointer`: name a block, or print nothing. -/
def printPointer (pe : PrintEnv) (b : Values.block) (ofs : Ptrofs) (acc : Doc) : Doc :=
  match invertLocalVariable pe.env b with
  | some id => printIdOfs pe.names id ofs acc
  | none =>
      match pe.ge with
      | none => acc
      | some ge =>
          match Globalenvs.Genv.invert_symbol ge.genv_genv b with
          | some id => printIdOfs pe.names id ofs acc
          | none => acc

/-- `PrintCsyntax.print_typed_value`. -/
def printTypedValue (pe : PrintEnv) (v : Values.val) (ty : Ctypes.type) (acc : Doc) : Doc :=
  match v, ty with
  | .Vint n, .Tint .I32 .Unsigned _ => str (str acc (toString (Wrd.unsigned n))) "U"
  | .Vint n, _ => str acc (toString (Wrd.signed n))
  | .Vfloat f, _ => str acc (CFormat.ocamlF15 f)
  | .Vsingle f, _ => str (str acc (CFormat.ocamlF15 (Float32.to_double f))) "f"
  | .Vlong n, .Tlong .Unsigned _ => str (str acc (toString (Wrd.unsigned n))) "LLU"
  | .Vlong n, _ => str (str acc (toString (Wrd.signed n))) "LL"
  | .Vptr b ofs, _ => str (printPointer pe b ofs (str acc "<ptr")) ">"
  | .Vundef, _ => str acc "<undef>"

/-- `PrintCsyntax.print_value`. -/
def printValue (pe : PrintEnv) (v : Values.val) (acc : Doc) : Doc := printTypedValue pe v .Tvoid acc

/-! ## Expressions

`PrintCsyntax.expr` wraps every node in `@[<hov 2>`, which is what makes the
box counter climb: with `pp_max_boxes = 10` a deep enough expression prints
`pp_ellipsis` -- a bare `.` -- instead of its tenth box, and nothing at all
below that. -/

mutual

/-- `PrintCsyntax.expr`, with the enclosing precedence as in the original.
    The `@[<hov 2>` is opened *before* the possible `(`, and closed after the
    possible `)`, exactly as the two `fprintf`s that bracket the match do. -/
partial def exprDoc (pe : PrintEnv) (prec : Nat) (e : Csyntax.expr) (acc : Doc) : Doc :=
  let (prec', assoc) := precedence e
  let (prec1, prec2) := if assoc == .LtoR then (prec', prec' + 1) else (prec' + 1, prec')
  let paren := prec' < prec
  let acc := ob acc .Hovbox 2
  let acc := if paren then str acc "(" else acc
  let acc :=
    match e with
    | .Eloc b ofs _ _ => str (printPointer pe b ofs (str acc "<loc")) ">"
    | .Evar id _ => str acc (pe.names.externAtom id)
    | .Ederef a1 _ => exprDoc pe prec' a1 (str acc "*")
    | .Efield a1 f _ =>
        str (str (exprDoc pe prec' a1 acc) ".") (pe.names.externAtom f)
    | .Evalof l _ => exprDoc pe prec l acc
    | .Eval v ty => printTypedValue pe v ty acc
    | .Esizeof ty _ => str (str (str acc "sizeof(") (nameType pe.names ty)) ")"
    | .Ealignof ty _ => str (str (str acc "__alignof__(") (nameType pe.names ty)) ")"
    | .Eunop .Oabsfloat a1 _ => str (exprDoc pe 2 a1 (str acc "__builtin_fabs(")) ")"
    | .Eunop op a1 _ => exprDoc pe prec' a1 (str acc (nameUnop op))
    | .Eaddrof a1 _ => exprDoc pe prec' a1 (str acc "&")
    | .Epostincr id a1 _ =>
        str (exprDoc pe prec' a1 acc) (match id with | .Incr => "++" | .Decr => "--")
    | .Ebinop op a1 a2 _ =>
        -- `"%a@ %s %a"`
        exprDoc pe prec2 a2 (str (str (sp (exprDoc pe prec1 a1 acc)) (nameBinop op)) " ")
    | .Ecast a1 ty =>
        exprDoc pe prec' a1 (str (str (str acc "(") (nameType pe.names ty)) ") ")
    | .Eassign a1 (.Ebuiltin (.EF_inline_asm txt _ clob) _ args _) _ =>
        extendedAsmDoc pe txt (some a1) args clob acc
    | .Eassign a1 a2 _ =>
        -- `"%a =@ %a"`
        exprDoc pe prec2 a2 (sp (str (exprDoc pe prec1 a1 acc) " ="))
    | .Eassignop op a1 a2 _ _ =>
        -- `"%a %s=@ %a"`
        exprDoc pe prec2 a2 (sp (str (str (str (exprDoc pe prec1 a1 acc) " ")
                                          (nameBinop op)) "="))
    | .Eseqand a1 a2 _ => exprDoc pe prec2 a2 (str (sp (exprDoc pe prec1 a1 acc)) "&& ")
    | .Eseqor a1 a2 _ => exprDoc pe prec2 a2 (str (sp (exprDoc pe prec1 a1 acc)) "|| ")
    | .Econdition a1 a2 a3 _ =>
        -- `"%a@ ? %a@ : %a"`
        exprDoc pe 4 a3 (str (sp (exprDoc pe 4 a2 (str (sp (exprDoc pe 4 a1 acc)) "? "))) ": ")
    | .Ecomma a1 a2 _ => exprDoc pe prec2 a2 (sp (str (exprDoc pe prec1 a1 acc) ","))
    | .Ecall a1 al _ =>
        -- `"%a@[<hov 1>(%a)@]"`
        cb (str (exprlistDoc pe true al (str (ob (exprDoc pe prec' a1 acc) .Hovbox 1) "(")) ")")
    | .Ebuiltin ef _ args _ =>
        match ef with
        | .EF_memcpy sz al =>
            -- `"__builtin_memcpy_aligned@[<hov 1>(%ld,@ %ld,@ %a)@]"`
            let acc := str (ob (str acc "__builtin_memcpy_aligned") .Hovbox 1) "("
            let acc := sp (str (str acc (toString (camlint sz))) ",")
            let acc := sp (str (str acc (toString (camlint al))) ",")
            cb (str (exprlistDoc pe true args acc) ")")
        | .EF_annot _ txt _ =>
            let acc := str (ob (str acc "__builtin_annot") .Hovbox 1) "("
            cb (str (exprlistDoc pe false args (str acc (ocamlString txt))) ")")
        | .EF_annot_val _ txt _ =>
            let acc := str (ob (str acc "__builtin_annot_intval") .Hovbox 1) "("
            cb (str (exprlistDoc pe false args (str acc (ocamlString txt))) ")")
        | .EF_external id _ =>
            cb (str (exprlistDoc pe true args (str (ob (str acc id) .Hovbox 1) "(")) ")")
        | .EF_runtime id _ =>
            cb (str (exprlistDoc pe true args (str (ob (str acc id) .Hovbox 1) "(")) ")")
        | .EF_inline_asm txt _ clob => extendedAsmDoc pe txt none args clob acc
        | .EF_debug kind txt _ =>
            -- `"__builtin_debug@[<hov 1>(%d,%S%a)@]"`
            let acc := str (ob (str acc "__builtin_debug") .Hovbox 1) "("
            let acc := str (str (str acc (toString kind)) ",")
                           (ocamlString (pe.names.externAtom txt))
            cb (str (exprlistDoc pe false args acc) ")")
        | .EF_builtin name _ =>
            cb (str (exprlistDoc pe true args (str (ob (str acc name) .Hovbox 1) "(")) ")")
        | _ =>
            let acc := str (ob (str acc "<unknown builtin>") .Hovbox 1) "("
            cb (str (exprlistDoc pe true args acc) ")")
    | .Eparen a1 tycast _ =>
        exprDoc pe prec' a1 (str (str (str acc "(") (nameType pe.names tycast)) ") ")
  cb (if paren then str acc ")" else acc)

/-- `PrintCsyntax.exprlist`: `if not first then fprintf p ",@ "`. -/
partial def exprlistDoc (pe : PrintEnv) (first : Bool) : Csyntax.exprlist → Doc → Doc
  | .Enil, acc => acc
  | .Econs r rl, acc =>
      let acc := if first then acc else sp (str acc ",")
      exprlistDoc pe false rl (exprDoc pe 2 r acc)

/-- `PrintCsyntax.extended_asm`. -/
partial def extendedAsmDoc (pe : PrintEnv) (txt : String) (res : Option Csyntax.expr)
    (args : Csyntax.exprlist) (clob : List String) (acc : Doc) : Doc :=
  -- `"asm volatile (@[<hv 0>%S"`
  let acc := str (ob (str acc "asm volatile (") .Hvbox 0) (ocamlString txt)
  let acc := str (sp acc) ":"
  let acc := match res with
             | none => acc
             | some e => str (exprDoc pe 0 e (str acc " \"=r\"(")) ")"
  let rec inputs (first : Bool) : Csyntax.exprlist → Doc → Doc
    | .Enil, acc => acc
    | .Econs e1 el, acc =>
        let acc := if first then acc else sp (str acc ",")
        inputs false el (str (exprDoc pe 0 e1 (str acc "\"r\"(")) ")")
  -- `"@ : @[<hov 0>%a@]"`
  let acc := cb (inputs true args (ob (str (sp acc) " : ") .Hovbox 0))
  let acc :=
    match clob with
    | [] => acc
    | c1 :: cl =>
        let acc := str (ob (str (sp acc) " : ") .Hovbox 0) (ocamlString c1)
        cb (cl.foldl (fun acc c => str (sp (str acc ",")) (ocamlString c)) acc)
  cb (str acc ")")

end

/-- `PrintCsyntax.print_expr`. -/
def printExpr (pe : PrintEnv) (e : Csyntax.expr) (acc : Doc) : Doc := exprDoc pe 0 e acc

/-! ## Statements

Statements are printed inside `Format` **vertical** boxes (`@[<v 2> … @]`), and
a vertical box breaks at *every* hint regardless of the margin, so the layout
of a block is fully determined; `@;<0 -2>` brings the closing brace back by
two.  The expressions inside sit in `hov` boxes and do wrap at the margin. -/

mutual

/-- `PrintCsyntax.print_stmt`. -/
partial def stmtDoc (pe : PrintEnv) : Csyntax.statement → Doc → Doc
  | .Sskip, acc => str acc "/*skip*/;"
  | .Sdo e, acc => str (printExpr pe e acc) ";"
  | .Ssequence s1 s2, acc => stmtDoc pe s2 (sp (stmtDoc pe s1 acc))
  -- `"@[<v 2>if (%a) {@ %a@;<0 -2>}@]"`
  | .Sifthenelse e s1 .Sskip, acc =>
      let acc := str (printExpr pe e (str (ob acc .Vbox 2) "if (")) ") {"
      cb (str (brk (stmtDoc pe s1 (sp acc)) 0 (-2)) "}")
  -- `"@[<v 2>if (%a) {@ %a@;<0 -2>} else {@ %a@;<0 -2>}@]"`
  | .Sifthenelse e s1 s2, acc =>
      let acc := str (printExpr pe e (str (ob acc .Vbox 2) "if (")) ") {"
      let acc := str (brk (stmtDoc pe s1 (sp acc)) 0 (-2)) "} else {"
      cb (str (brk (stmtDoc pe s2 (sp acc)) 0 (-2)) "}")
  -- `"@[<v 2>while (%a) {@ %a@;<0 -2>}@]"`
  | .Swhile e s, acc =>
      let acc := str (printExpr pe e (str (ob acc .Vbox 2) "while (")) ") {"
      cb (str (brk (stmtDoc pe s (sp acc)) 0 (-2)) "}")
  -- `"@[<v 2>do {@ %a@;<0 -2>} while(%a);@]"`
  | .Sdowhile e s, acc =>
      let acc := str (brk (stmtDoc pe s (sp (str (ob acc .Vbox 2) "do {"))) 0 (-2)) "} while("
      cb (str (printExpr pe e acc) ");")
  -- `"@[<v 2>for (@[<hv 0>%a;@ %a;@ %a) {@]@ %a@;<0 -2>}@]"`
  | .Sfor sInit e sIter sBody, acc =>
      let acc := ob (str (ob acc .Vbox 2) "for (") .Hvbox 0
      let acc := sp (str (stmtForDoc pe sInit acc) ";")
      let acc := sp (str (printExpr pe e acc) ";")
      let acc := cb (str (stmtForDoc pe sIter acc) ") {")
      cb (str (brk (stmtDoc pe sBody (sp acc)) 0 (-2)) "}")
  | .Sbreak, acc => str acc "break;"
  | .Scontinue, acc => str acc "continue;"
  -- `"@[<v 2>switch (%a) {@ %a@;<0 -2>}@]"`
  | .Sswitch e cases, acc =>
      let acc := str (printExpr pe e (str (ob acc .Vbox 2) "switch (")) ") {"
      cb (str (brk (casesDoc pe cases (sp acc)) 0 (-2)) "}")
  | .Sreturn none, acc => str acc "return;"
  | .Sreturn (some e), acc => str (printExpr pe e (str acc "return ")) ";"
  -- `"%s:@ %a"`: the break belongs to the *enclosing* box, so a labelled
  -- statement stays at the same indent.
  | .Slabel lbl s1, acc =>
      stmtDoc pe s1 (sp (str (str acc (pe.names.externAtom lbl)) ":"))
  | .Sgoto lbl, acc => str (str (str acc "goto ") (pe.names.externAtom lbl)) ";"

/-- `PrintCsyntax.print_cases`.  A case with a statement opens its own
    `@[<v 2>`; a fall-through label does not. -/
partial def casesDoc (pe : PrintEnv) : Csyntax.labeled_statements → Doc → Doc
  | .LSnil, acc => acc
  -- `"%a:@ %a"`
  | .LScons lbl .Sskip rem, acc => casesDoc pe rem (sp (str (caseLabelDoc lbl acc) ":"))
  -- `"@[<v 2>%a:@ %a@]@ %a"`
  | .LScons lbl s rem, acc =>
      let acc := sp (str (caseLabelDoc lbl (ob acc .Vbox 2)) ":")
      casesDoc pe rem (sp (cb (stmtDoc pe s acc)))

/-- `PrintCsyntax.print_case_label`. -/
partial def caseLabelDoc : Option Int → Doc → Doc
  | none, acc => str acc "default"
  | some lbl, acc => str (str acc "case ") (toString lbl)

/-- `PrintCsyntax.print_stmt_for`. -/
partial def stmtForDoc (pe : PrintEnv) : Csyntax.statement → Doc → Doc
  | .Sskip, acc => str acc "/*nothing*/"
  | .Sdo e, acc => printExpr pe e acc
  | .Ssequence s1 s2, acc => stmtForDoc pe s2 (str (stmtForDoc pe s1 acc) ", ")
  | s, acc => str (stmtDoc pe s (str acc "({ ")) " })"

end

/-- `PrintCsyntax.print_stmt`, as a self-contained token stream. -/
def printStmt (pe : PrintEnv) (s : Csyntax.statement) (acc : Doc) : Doc := stmtDoc pe s acc

end PrintCsyntax
end CompCert
