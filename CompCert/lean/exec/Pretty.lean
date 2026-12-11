-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

/-! Lean-only, no Rocq counterpart: the box pretty-printer behind the interpreter's diagnostics
    and traces. Untrusted, outside the theorem. -/

/-!
# A box pretty-printer

`PrintCsyntax` and `Interp` describe their output as a flat stream of `Pretty.Tok`s: text, break
hints, box openings and closings, line ends. The printer turns that stream into text with the
layout `ccomp -interp` produces.

The stream is cut into *paragraphs* at each `endLine`. A paragraph is parsed into a tree of
nested boxes (`Node`), measured bottom-up, then laid out top-down from column 0:

* a box other than `v` whose whole content fits in the rest of the line is laid out flat,
  every break a run of blanks;
* otherwise its breaks follow its kind: `h` never breaks, `v` and `hv` break at every hint, and
  `hov` (packed) breaks only where the text up to its next break would not fit;
* a break that goes to a new line indents to the box's column plus the break's offset, never
  beyond `indentLimit`; opening a box beyond `indentLimit` first returns to the enclosing box's
  column, if that box can break.

Text after a box's end is not taken into account when deciding the breaks inside it, so a line
may overrun the width. Widths are counted in `Char`s, which for the interpreter's strings are
bytes (C strings are read one `Char` per byte, and written back byte by byte); a newline inside a
text fragment counts as one column, like any other character.

Nesting is bounded: the paragraph itself is the first level, and with a limit of `n` levels a box
opened at level `n` prints as `.`, while everything inside it is dropped. The limit is applied as
the stream arrives (so `boxLimit` affects what follows it) and is meant to change between boxes,
at the paragraph level; limits below 2 are ignored.
-/

namespace CompCert
namespace Pretty

/-- How a box breaks when its content does not fit on the rest of the line. -/
inductive BoxKind where
  /-- `h`: never breaks. -/
  | horizontal
  /-- `v`: breaks at every hint, even if the content would fit. -/
  | vertical
  /-- `hv`: all on one line, or every hint a line break. -/
  | allOrNothing
  /-- `hov`: fills each line, breaking only where needed. -/
  | packed
  deriving Repr, DecidableEq, Inhabited

/-- One element of the stream a printer consumes. -/
inductive Tok where
  /-- A text fragment, never split. -/
  | text (s : String)
  /-- A break hint: `spaces` blanks if the line goes on, or a new line indented by `offset`
      relative to the enclosing box. -/
  | brk (spaces : Nat) (offset : Int)
  /-- Opens a box whose broken lines are indented by `indent` from where it opens. -/
  | push (kind : BoxKind) (indent : Int)
  /-- Closes the innermost open box. -/
  | pop
  /-- Closes every open box, prints the paragraph and ends the line. -/
  | endLine
  /-- Sets the nesting limit for the boxes opened from here on. -/
  | boxLimit (n : Nat)
  deriving Repr, Inhabited

/-- A token stream under construction. -/
abbrev Doc := Array Tok

/-- The largest native OCaml integer, `2^62 - 1`: "no nesting limit". -/
def unlimited : Nat := 4611686018427387903

/-- The paragraph layout parameters. -/
structure Config where
  /-- Columns per line. -/
  width : Nat
  /-- No broken line is indented further than this column. -/
  indentLimit : Nat
  deriving Inhabited

/-! ## Paragraph trees

A paragraph is laid out once it is complete, but the layout must be the one a printer working
*as the stream arrives* produces: such a printer prints a box or a break as soon as it knows its
extent (where the box ends, where the next break of the same box is), or as soon as the text
waiting behind it no longer fits on the line, at which point it gives up and treats the element
as too wide, even if its extent would have turned out to fit. Text arriving is the only thing
that makes it print. Each node therefore records, besides its extent, *when* in the stream that
extent becomes known; `Layout.settle` replays the timing. -/

/-- A stream position no paragraph reaches: "never known". -/
private def never : Nat := 4611686018427387903

/-- A size no line can hold. -/
private def huge : Nat := 4611686018427387903

/-- Where a box or a break sits in the paragraph's stream, and what is known about its extent. -/
structure Span where
  /-- Index of its token in the paragraph's stream (the outer box is 0). -/
  pos : Nat
  /-- Width of the stream before it. -/
  start : Nat
  /-- Index of the token that reveals its extent, or `never`. -/
  known : Nat := never
  /-- Its extent: a box's whole content; for a break, its blanks plus what follows up to the
      next break of the same box, that break's blanks included, or up to the box's end. -/
  size : Nat := 0
  deriving Inhabited

/-- A parsed paragraph. -/
inductive Node where
  | text (s : String) (pos : Nat)
  | brk (spaces : Nat) (offset : Int) (span : Span)
  | box (kind : BoxKind) (indent : Int) (span : Span) (kids : Array Node)
  deriving Inhabited

/-- A box being parsed: its children so far, and its last break while that one's extent is still
    open. -/
private structure Frame where
  kind : BoxKind
  indent : Int
  span : Span
  kids : Array Node := #[]
  lastBreak : Option Nat := none
  deriving Inhabited

namespace Frame

/-- The extent of the frame's last break ends at stream position `pos`, width `w`. -/
private def closeBreak (f : Frame) (pos w : Nat) : Frame :=
  match f.lastBreak with
  | some i =>
      match f.kids[i]! with
      | .brk n o sp =>
          { f with kids := f.kids.set! i (.brk n o { sp with known := pos, size := w - sp.start }),
                   lastBreak := none }
      | _ => f
  | none => f

private def add (f : Frame) (n : Node) : Frame := { f with kids := f.kids.push n }

end Frame

/-- A parsed paragraph: the outer box, the stream positions of its text fragments with the
    stream width once each is in, and the position of the paragraph's end. -/
structure Paragraph where
  root : Node
  texts : Array (Nat × Nat)
  stop : Nat

/-- Builds the tree of a paragraph from its (already depth-filtered) tokens. Boxes still open at
    the end are closed there; the outer box never is. -/
def parse (toks : Array Tok) : Paragraph := Id.run do
  let mut stack : Array Frame := #[{ kind := .packed, indent := 0, span := { pos := 0, start := 0 } }]
  let mut texts : Array (Nat × Nat) := #[]
  let mut w := 0
  let mut pos := 0
  let top := fun (st : Array Frame) (g : Frame → Frame) => st.modify (st.size - 1) g
  -- Closing a box: it ends at `pos`, and so does its last break.
  let close := fun (st : Array Frame) (pos w : Nat) =>
    let f := (st.back!).closeBreak pos w
    let node := Node.box f.kind f.indent { f.span with known := pos, size := w - f.span.start } f.kids
    top st.pop (·.add node)
  for t in toks do
    pos := pos + 1
    match t with
    | .text s =>
        w := w + s.length
        texts := texts.push (pos, w)
        stack := top stack (·.add (.text s pos))
    | .brk n o =>
        let p := pos
        let w0 := w
        stack := top stack fun f =>
          let f := f.closeBreak p (w0 + n)
          { f.add (.brk n o { pos := p, start := w0 }) with lastBreak := some f.kids.size }
        w := w + n
    | .push k i => stack := stack.push { kind := k, indent := i, span := { pos, start := w } }
    | .pop => if stack.size > 1 then stack := close stack pos w
    | .endLine | .boxLimit _ => pure ()
  pos := pos + 1
  while stack.size > 1 do
    stack := close stack pos w
  let f := stack[0]!
  return { root := .box f.kind f.indent f.span f.kids, texts, stop := pos }

/-! ## Layout -/

/-- How a box being laid out treats its breaks, once the fit decision is made. -/
private inductive Mode where
  | flat | horizontal | vertical | packed
  deriving DecidableEq

private structure Open where
  mode : Mode
  /-- The column broken lines of this box start from (before the break's offset). -/
  column : Int

private structure Layout where
  cfg : Config
  par : Paragraph
  out : String := ""
  col : Int := 0
  /-- The stream position at which the last element was printed. -/
  clock : Nat := 0

namespace Layout

def emitText (L : Layout) (s : String) : Layout :=
  { L with out := L.out ++ s, col := L.col + s.length }

def emitSpaces (L : Layout) (n : Nat) : Layout :=
  { L with out := L.out.pushn ' ' n, col := L.col + n }

/-- A new line indented to `target`, capped at the indentation limit. -/
def newLine (L : Layout) (target : Int) : Layout :=
  let ind := min (L.cfg.indentLimit : Int) target
  { L with out := (L.out.push '\n').pushn ' ' ind.toNat, col := ind }

def room (L : Layout) : Int := (L.cfg.width : Int) - L.col

/-- The first text fragment at or after stream position `p` (binary search). -/
def firstText (L : Layout) (p : Nat) : Nat := Id.run do
  let ts := L.par.texts
  let mut lo := 0
  let mut hi := ts.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if ts[mid]!.1 < p then lo := mid + 1 else hi := mid
  return lo

/-- When, and with what extent, a box or break is printed. It becomes a candidate once it is in
    the stream and everything before it is printed; from then on, at each text fragment, it is
    printed with its extent if that is known, or as too wide if the stream since its start no
    longer fits in the room left. At the paragraph's end, an unknown extent is too wide. -/
def settle (L : Layout) (sp : Span) : Layout × Nat := Id.run do
  let from_ := max sp.pos L.clock
  let mut i := L.firstText from_
  let ts := L.par.texts
  while i < ts.size do
    let (p, w) := ts[i]!
    if sp.known ≤ p then return ({ L with clock := p }, sp.size)
    if ((w - sp.start : Nat) : Int) ≥ L.room then return ({ L with clock := p }, huge)
    i := i + 1
  let L := { L with clock := L.par.stop }
  return (L, if sp.known ≤ L.par.stop then sp.size else huge)

mutual

partial def node (L : Layout) (o : Open) : Node → Layout
  | .text s p => { L.emitText s with clock := max L.clock p }
  | .brk n off sp =>
      let (L, size) := L.settle sp
      match o.mode with
      | .flat | .horizontal => L.emitSpaces n
      | .vertical => L.newLine (o.column + off)
      | .packed => if (size : Int) > L.room then L.newLine (o.column + off) else L.emitSpaces n
  | .box k ind sp kids =>
      let (L, size) := L.settle sp
      -- Too far right to open a box: go back to the enclosing box's column first, if it can
      -- break.
      let L := if L.col > L.cfg.indentLimit && o.mode != .flat && o.mode != .horizontal
                    && o.column < L.col
               then L.newLine o.column else L
      let mode : Mode :=
        if k == .vertical then .vertical
        else if (size : Int) ≤ L.room then .flat
        else match k with
          | .horizontal => .horizontal
          | .vertical | .allOrNothing => .vertical
          | .packed => .packed
      let inner : Open := { mode, column := L.col + ind }
      kids.foldl (fun L c => L.node inner c) L

end

end Layout

/-- Lays out one paragraph from column 0. -/
def layout (cfg : Config) (toks : Array Tok) : String :=
  let par := parse toks
  ((Layout.mk cfg par "" 0 0).node { mode := .packed, column := 0 } par.root).out

/-! ## The printer -/

/-- A printer: what was printed so far, plus the paragraph being collected. -/
structure Printer where
  cfg : Config
  /-- The current nesting limit. -/
  limit : Nat
  /-- Finished paragraphs. -/
  out : String := ""
  /-- Tokens of the current paragraph, with over-deep boxes already elided. -/
  para : Array Tok := #[]
  /-- Nesting level; the paragraph's outer box is level 1. -/
  depth : Nat := 1
  deriving Inhabited

namespace Printer

/-- `ccomp -interp`'s settings: 78 columns, indentation up to 30, ten levels of boxes. -/
def stock : Printer := { cfg := { width := 78, indentLimit := 30 }, limit := 10 }

/-- `-canonical-trace`: nothing wraps and nothing is elided. -/
def canonical : Printer :=
  { cfg := { width := 1000000000, indentLimit := 999999999 }, limit := unlimited }

/-- Consumes one token. -/
def feed1 (p : Printer) (t : Tok) : Printer :=
  match t with
  | .text _ | .brk _ _ => if p.depth < p.limit then { p with para := p.para.push t } else p
  | .push _ _ =>
      let depth := p.depth + 1
      let para := if depth < p.limit then p.para.push t
                  else if depth == p.limit then p.para.push (.text ".") else p.para
      { p with para, depth }
  | .pop =>
      if p.depth ≤ 1 then p
      else { p with para := if p.depth < p.limit then p.para.push t else p.para, depth := p.depth - 1 }
  | .endLine => { p with out := p.out ++ layout p.cfg p.para ++ "\n", para := #[], depth := 1 }
  | .boxLimit n => if n > 1 then { p with limit := n } else p

/-- Consumes a token stream. -/
def feed (p : Printer) (d : Doc) : Printer := d.foldl feed1 p

/-- Everything printed, the pending paragraph included (with its boxes closed, no line end). -/
def finish (p : Printer) : String := p.out ++ layout p.cfg p.para

end Printer

/-- A stream laid out on a single line: every break as its blanks, no nesting limit. -/
def oneLine (d : Doc) : String :=
  d.foldl (fun s t => match t with
    | .text x => s ++ x
    | .brk n _ => s.pushn ' ' n
    | _ => s) ""

end Pretty
end CompCert
