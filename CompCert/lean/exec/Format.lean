/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: a port of
OCaml's `Format` pretty-printing engine (an OCaml library, not a Rocq file), used by the printers of
`interp`. Untrusted, outside the theorem. -/

/-!
# Port of OCaml's `Format` pretty-printing engine

`driver/Interp.ml` and `cfrontend/PrintCsyntax.ml` print through OCaml's
`Format`, so the line breaks, the indentation and even the `.` that stands for
an elided box are part of what `ccomp -interp -trace` writes.  Reproducing the
trace byte for byte means reproducing the engine, which is what this module
does: it is a transcription of `stdlib/format.ml` (OCaml 4.14), the same
functions under the same names.

The pieces that matter here are

* the **queue** of `pp_token`s with a lookahead: a token is printed only once
  its `size` is known, i.e. once the engine can tell whether the box it belongs
  to fits on the current line (`advance_left`, `set_size`, `scan_push`);
* `pp_margin` (78), `pp_max_indent` (`Interp.ml` lowers it to 30) and the rule
  that a box whose insertion point is past `max_indent` is *rejected on the
  left* by simulating a break (`pp_force_break_line`);
* `pp_max_boxes` (`Interp.ml` lowers it to 10): the box that would be the
  `max_boxes`-th prints `pp_ellipsis` (`"."`) instead, and everything printed
  at or below that depth is dropped.

Two representations appear below.  `Tok` is `format.ml`'s `pp_token`, the thing
that goes in the queue.  `Item` is one *printing command* -- what one directive
of an OCaml format string does -- and a `List Item` is the token stream that
`PrintCsyntax` and `Interp` emit in place of building strings.  `render` feeds
a token stream to the engine.

`format.ml` mutates the queue elements through the scan stack, which aliases
them; here the queue is an `Array` and the scan stack holds indices into it,
which is the same aliasing made explicit.
-/

namespace CompCert
namespace Fmt

/-! ## Tokens and boxes -/

/-- `format.ml`'s `box_type`. -/
inductive BoxType where
  | Hbox | Vbox | Hvbox | Hovbox | Box | Fits
  deriving Repr, DecidableEq, Inhabited

/-- `format.ml`'s `pp_token`, restricted to the constructors CompCert emits.
    A `brk` is a `Pp_break` whose `fits` is `("", width, "")` and whose
    `breaks` is `("", offset, "")`, i.e. exactly what `pp_print_break` builds;
    the tabulation tokens and the semantic tags are not used. -/
inductive Tok where
  | text (s : String)
  | brk (width offset : Int)
  | boxBegin (indent : Int) (ty : BoxType)
  | boxEnd
  | forcedNewline
  deriving Inhabited

/-- `format.ml`'s `pp_queue_elem`.  A negative `size` is `Size.unknown`. -/
structure QElem where
  size : Int
  token : Tok
  length : Int
  deriving Inhabited

/-- `format.ml`'s `pp_scan_elem`.  `idx` indexes the queue; `none` is the
    detached element `initialize_scan_stack` pushes, which is not in the
    queue and whose `left_total = -1` always makes it obsolete. -/
structure ScanElem where
  leftTotal : Int
  idx : Option Nat
  deriving Inhabited

/-- `format.ml`'s `pp_format_elem`. -/
structure BoxElem where
  boxType : BoxType
  width : Int
  deriving Inhabited

/-- `format.ml`'s `pp_infinity`. -/
def ppInfinity : Int := 1000000010

/-- `Size.is_known`. -/
def isKnown (n : Int) : Bool := n ≥ 0

/-- `format.ml`'s `formatter`, minus the output hooks (output is accumulated
    in `out`) and the tag machinery (`Interp.ml` never opens a tag). -/
structure State where
  scanStack : List ScanElem := []
  formatStack : List BoxElem := []
  margin : Int := 78
  minSpaceLeft : Int := 10
  maxIndent : Int := 68
  spaceLeft : Int := 78
  currentIndent : Int := 0
  isNewLine : Bool := true
  leftTotal : Int := 1
  rightTotal : Int := 1
  currDepth : Int := 1
  /-- OCaml's default is `max_int`; any value past the depths in play. -/
  maxBoxes : Int := 1000000000
  ellipsis : String := "."
  queue : Array QElem := #[]
  /-- The index of the queue's first live element (`Queue.take` bumps it). -/
  qhead : Nat := 0
  out : String := ""
  deriving Inhabited

/-! ## Output -/

/-- `display_newline`. -/
private def outputNewline (st : State) : State := { st with out := st.out.push '\n' }

/-- `display_blanks`, which prints nothing for a non-positive count. -/
private def outputSpaces (st : State) (n : Int) : State :=
  if n > 0 then { st with out := st.out ++ String.ofList (List.replicate n.toNat ' ') } else st

/-- `display_indent` is `display_blanks`. -/
private def outputIndent (st : State) (n : Int) : State := outputSpaces st n

/-! ## Formatting one token -/

/-- `format_pp_text`. -/
private def formatPpText (st : State) (size : Int) (text : String) : State :=
  { st with spaceLeft := st.spaceLeft - size, out := st.out ++ text, isNewLine := false }

/-- `format_string`: a string is formatted by its length, if not empty. -/
private def formatString (st : State) (s : String) : State :=
  if s.isEmpty then st else formatPpText st (s.length : Int) s

/-- `break_new_line`, with the `before`/`after` strings of `pp_print_break`
    (both empty).  Note `Int.min pp_max_indent indent`: this is where a
    continuation line gets capped at `max_indent`. -/
private def breakNewLine (st : State) (offset width : Int) : State :=
  let st := outputNewline st
  let st := { st with isNewLine := true }
  let indent := st.margin - width + offset
  let realIndent := min st.maxIndent indent
  let st := { st with currentIndent := realIndent, spaceLeft := st.margin - realIndent }
  outputIndent st realIndent

/-- `break_line`: a forced break adds no offset. -/
private def breakLine (st : State) (width : Int) : State := breakNewLine st 0 width

/-- `break_same_line`. -/
private def breakSameLine (st : State) (width : Int) : State :=
  outputSpaces { st with spaceLeft := st.spaceLeft - width } width

/-- `pp_force_break_line`: a box that cannot be opened where it stands is
    rejected on the left by simulating a break in the enclosing box. -/
private def ppForceBreakLine (st : State) : State :=
  match st.formatStack with
  | [] => outputNewline st
  | b :: _ =>
      if b.width > st.spaceLeft then
        match b.boxType with
        | .Fits | .Hbox => st
        | .Vbox | .Hvbox | .Hovbox | .Box => breakLine st b.width
      else st

/-- `format_pp_token`. -/
private def formatPpToken (st : State) (size : Int) : Tok → State
  | .text s => formatPpText st size s
  | .boxBegin off ty =>
      let insertionPoint := st.margin - st.spaceLeft
      let st := if insertionPoint > st.maxIndent then ppForceBreakLine st else st
      let width := st.spaceLeft - off
      let boxType :=
        match ty with
        | .Vbox => .Vbox
        | _ => if size > st.spaceLeft then ty else .Fits
      { st with formatStack := { boxType := boxType, width := width } :: st.formatStack }
  | .boxEnd => { st with formatStack := st.formatStack.tail }
  | .forcedNewline =>
      match st.formatStack with
      | [] => outputNewline st
      | b :: _ => breakLine st b.width
  | .brk width offset =>
      match st.formatStack with
      | [] => st
      | b :: _ =>
          -- `before` is always empty here, so `String.length before = 0`.
          match b.boxType with
          | .Hovbox =>
              if size > st.spaceLeft then breakNewLine st offset b.width
              else breakSameLine st width
          | .Box =>
              if st.isNewLine then breakSameLine st width
              else if size > st.spaceLeft then breakNewLine st offset b.width
              else if st.currentIndent > st.margin - b.width + offset then
                breakNewLine st offset b.width
              else breakSameLine st width
          | .Hvbox | .Vbox => breakNewLine st offset b.width
          | .Fits | .Hbox => breakSameLine st width

/-! ## The queue -/

/-- `advance_left`: print every token whose size is known, and, once the
    material waiting in the queue can no longer fit on the line, the tokens
    whose size is still unknown too (as `pp_infinity`). -/
private partial def advanceLeft (st : State) : State :=
  if h : st.qhead < st.queue.size then
    let e := st.queue[st.qhead]
    let pending := st.rightTotal - st.leftTotal
    if isKnown e.size || pending ≥ st.spaceLeft then
      let st := { st with qhead := st.qhead + 1 }
      let size := if isKnown e.size then e.size else ppInfinity
      let st := formatPpToken st size e.token
      advanceLeft { st with leftTotal := e.length + st.leftTotal }
    else st
  else st

/-- `pp_enqueue`, returning the index the element got. -/
private def ppEnqueue (st : State) (e : QElem) : State × Nat :=
  ({ st with rightTotal := st.rightTotal + e.length, queue := st.queue.push e },
   st.queue.size)

/-- `enqueue_advance`. -/
private def enqueueAdvance (st : State) (e : QElem) : State :=
  advanceLeft (ppEnqueue st e).1

/-- `enqueue_string_as`. -/
private def enqueueStringAs (st : State) (size : Int) (s : String) : State :=
  enqueueAdvance st { size := size, token := .text s, length := size }

/-- `enqueue_string`. -/
private def enqueueString (st : State) (s : String) : State :=
  enqueueStringAs st (s.length : Int) s

/-! ## The scan stack -/

/-- `initialize_scan_stack`. -/
private def initializeScanStack (st : State) : State :=
  { st with scanStack := [{ leftTotal := -1, idx := none }] }

/-- `set_size`: give the pending break (`ty = true`) or the pending box
    (`ty = false`) on top of the scan stack its definitive size, which is the
    width of everything enqueued since it was pushed. -/
private def setSize (st : State) (ty : Bool) : State :=
  match st.scanStack with
  | [] => st                                     -- the scan stack is never empty
  | se :: rest =>
      if se.leftTotal < st.leftTotal then initializeScanStack st
      else
        match se.idx with
        | none => st
        | some i =>
            let qe := st.queue[i]!
            let resize (st : State) : State :=
              { st with queue := st.queue.set! i { qe with size := st.rightTotal + qe.size },
                        scanStack := rest }
            match qe.token with
            | .brk _ _ => if ty then resize st else st
            | .boxBegin _ _ => if !ty then resize st else st
            | _ => st

/-- `scan_push`. -/
private def scanPush (st : State) (b : Bool) (e : QElem) : State :=
  let (st, i) := ppEnqueue st e
  let st := if b then setSize st true else st
  { st with scanStack := { leftTotal := st.rightTotal, idx := some i } :: st.scanStack }

/-! ## Opening and closing boxes -/

/-- `pp_open_box_gen`: past `pp_max_boxes`, the box is replaced by the
    ellipsis (once) and then by nothing at all. -/
def openBoxGen (st : State) (indent : Int) (ty : BoxType) : State :=
  let st := { st with currDepth := st.currDepth + 1 }
  if st.currDepth < st.maxBoxes then
    scanPush st false { size := -st.rightTotal, token := .boxBegin indent ty, length := 0 }
  else if st.currDepth == st.maxBoxes then enqueueString st st.ellipsis
  else st

/-- `pp_close_box`. -/
def closeBox (st : State) : State :=
  if st.currDepth > 1 then
    let st :=
      if st.currDepth < st.maxBoxes then
        let (st, _) := ppEnqueue st { size := 0, token := .boxEnd, length := 0 }
        setSize (setSize st true) false
      else st
    { st with currDepth := st.currDepth - 1 }
  else st

/-! ## Printing -/

/-- `pp_print_as_size`, hence `pp_print_string`: text printed at or past
    `max_boxes` is dropped. -/
def printString (st : State) (s : String) : State :=
  if st.currDepth < st.maxBoxes then enqueueStringAs st (s.length : Int) s else st

/-- `pp_print_break`, i.e. the `@;<width offset>` directive (`@ ` is
    `@;<1 0>`, `@,` is `@;<0 0>`). -/
def printBreak (st : State) (width offset : Int) : State :=
  if st.currDepth < st.maxBoxes then
    scanPush st true { size := -st.rightTotal, token := .brk width offset, length := width }
  else st

/-- `pp_force_newline`, i.e. `@\n`. -/
def forceNewline (st : State) : State :=
  if st.currDepth < st.maxBoxes then
    enqueueAdvance st { size := 0, token := .forcedNewline, length := 0 }
  else st

/-! ## Flushing, and the geometry -/

/-- `pp_rinit`, which `pp_clear_queue` and `pp_open_sys_box` are folded into. -/
def rinit (st : State) : State :=
  let st := { st with leftTotal := 1, rightTotal := 1, queue := #[], qhead := 0,
                      formatStack := [], currentIndent := 0, currDepth := 0,
                      spaceLeft := st.margin }
  let st := initializeScanStack st
  openBoxGen st 0 .Hovbox

/-- `pp_flush_queue`: close every open box, force the queue out, then reset.
    `b` says whether to end with a newline, i.e. `@.` versus `%!`. -/
partial def flushQueue (st : State) (b : Bool) : State :=
  let rec closeAll (st : State) : State :=
    if st.currDepth > 1 then closeAll (closeBox st) else st
  let st := closeAll st
  let st := advanceLeft { st with rightTotal := ppInfinity }
  let st := if b then outputNewline st else st
  rinit st

/-- `pp_print_newline`, i.e. the `@.` directive. -/
def printNewline (st : State) : State := flushQueue st true

/-- `pp_print_flush`, i.e. `%!` and OCaml's `at_exit` handler. -/
def printFlush (st : State) : State := flushQueue st false

/-- `pp_set_min_space_left`. -/
def setMinSpaceLeft (st : State) (n : Int) : State :=
  if n ≥ 1 then rinit { st with minSpaceLeft := n, maxIndent := st.margin - n } else st

/-- `pp_set_max_indent`. -/
def setMaxIndent (st : State) (n : Int) : State :=
  if n > 1 then setMinSpaceLeft st (st.margin - n) else st

/-- `pp_set_max_boxes`. -/
def setMaxBoxes (st : State) (n : Int) : State :=
  if n > 1 then { st with maxBoxes := n } else st

/-- `pp_limit`. -/
def ppLimit (n : Int) : Int := if n < ppInfinity then n else ppInfinity - 1

/-- `pp_set_margin`, which tries to keep `max_indent` where it was and then
    rebuilds the invariants through `pp_set_max_indent`. -/
def setMargin (st : State) (n : Int) : State :=
  if n ≥ 1 then
    let n := ppLimit n
    let st := { st with margin := n }
    let newMaxIndent :=
      if st.maxIndent ≤ st.margin then st.maxIndent
      else max (max (st.margin - st.minSpaceLeft) (st.margin / 2)) 1
    setMaxIndent st newMaxIndent
  else st

/-- The state `pp_make_formatter` builds: a dummy `hov 0` box is already open
    and already in the queue. -/
def initState : State :=
  let sysTok : QElem := { size := -1, token := .boxBegin 0 .Hovbox, length := 0 }
  { queue := #[sysTok], qhead := 0,
    scanStack := [{ leftTotal := 1, idx := some 0 }, { leftTotal := -1, idx := none }] }

/-! ## The two geometries the driver uses -/

/-- OCaml's `max_int` on a 64-bit host, which is what `-canonical-trace`
    passes to `pp_set_max_boxes`. -/
def ocamlMaxInt : Int := 4611686018427387903

/-- The margin `-canonical-trace` sets.  It has to stay below `pp_infinity`,
    which `pp_limit` would otherwise clamp it to. -/
def canonicalMargin : Int := 1000000000

/-- `execute`'s stock geometry: `pp_set_max_indent p 30; pp_set_max_boxes p 10`
    on the default margin of 78.  The order matters -- `set_max_indent`
    re-initialises the formatter, `set_max_boxes` does not. -/
def stockState : State := setMaxBoxes (setMaxIndent initState 30) 10

/-- The geometry `-canonical-trace` installs: an unbounded margin, an
    unbounded indent and an unbounded box count.

With no margin to overflow, an `hv`/`hov` box always fits, so it is opened as
`Pp_fits` and every one of its break hints prints its `fits` spaces; only a
`v` box breaks, at `margin - width + offset` where `width` was `space_left` at
the point the box opened, i.e. at *(column where the box opened) + (box
indent) + (break offset)*.  With no box limit nothing is elided, so the
canonical trace is lossless where the stock one prints `pp_ellipsis`. -/
def canonicalState : State :=
  setMaxBoxes (setMaxIndent (setMargin initState canonicalMargin) (canonicalMargin - 1))
    ocamlMaxInt

/-! ## The token stream

One `Item` is one directive of an OCaml format string.  `PrintCsyntax` and
`Interp` emit `Array Item`s that mirror their `fprintf`s directive by
directive; a literal between two conversions is one `str`, and so is each
conversion's own output, because `Format`'s queue lookahead can in principle
tell the two apart. -/

inductive Item where
  /-- `pp_print_string`, i.e. a literal or a `%s`/`%d`/... conversion. -/
  | str (s : String)
  /-- `@[<hov n>`, `@[<v n>`, `@[<hv n>`, `@[<h>`. -/
  | openBox (ty : BoxType) (indent : Int)
  /-- `@]`. -/
  | closeBox
  /-- `@;<width offset>`; `@ ` is `brk 1 0`. -/
  | brk (width offset : Int)
  /-- `@.`. -/
  | flushNewline
  /-- `@\n`. -/
  | forceNewline
  /-- `Format.pp_set_max_boxes`, which `Interp.ml` raises before reporting a
      stuck state. -/
  | setMaxBoxes (n : Int)
  deriving Inhabited

/-- Feed one command to the engine. -/
def step (st : State) : Item → State
  | .str s => printString st s
  | .openBox ty indent => openBoxGen st indent ty
  | .closeBox => Fmt.closeBox st
  | .brk w o => printBreak st w o
  | .flushNewline => printNewline st
  | .forceNewline => Fmt.forceNewline st
  | .setMaxBoxes n => Fmt.setMaxBoxes st n

/-- Feed a token stream to the engine. -/
def render (st : State) (items : Array Item) : State := items.foldl step st

/-- The one-line rendering, for the places that want a plain string rather
    than a laid-out one (the built-in examples' event list): every break
    becomes its `fits` spaces and the boxes are ignored. -/
def renderOneLine (items : Array Item) : String :=
  items.foldl (fun acc it =>
    match it with
    | .str s => acc ++ s
    | .brk w _ => acc ++ String.ofList (List.replicate w.toNat ' ')
    | _ => acc) ""

end Fmt
end CompCert
