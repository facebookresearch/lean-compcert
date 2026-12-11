-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

import Test.Examples
import CompCert.lean.exec.Load

/-!
The `interp` command.

    interp                       run the built-in example programs
    interp [opts] <file.sexp>    run a program exported by tools/csyntax2sexp

Options: `-trace` (print every reduction rule), `-canonical-trace` (the same,
with `Format`'s margin and box limit lifted, which `tools/ccomp-canon`
mirrors), `-quiet` (`ccomp -interp -quiet`: no observable-event banners),
`-all` (explore every schedule),
`-random` (follow a random schedule), `-fuel N`, and `-divergence-report`,
which writes on standard error the machine-readable block `tools/difftest.sh`
uses to check a known class of divergence from `ccomp -interp`.
-/

open CompCert

def describe : Interp.RunResult → String
  | .Terminated code n => s!"exit {Wrd.signed code}  ({n} steps)"
  | .Stuck n s => s!"UNDEFINED BEHAVIOUR after {n} steps, in {Interp.stringOfState s}"
  | .OutOfFuel n => s!"out of fuel after {n} steps"
  | .Explored g n stuck =>
      s!"{n} distinct states in {g} generations, " ++
      (if stuck then "at least one is stuck" else "none is stuck")

/-! ## Built-in examples -/

def runExample (name : String) (p : Errors.res Csyntax.program) (expected : String) : IO Bool := do
  match p with
  | .Error _ => IO.println s!"  {name}: program does not build"; return false
  | .OK p =>
      match Interp.run p with
      | .error f => IO.println s!"  {name}: {f.message}"; return false
      | .ok r =>
          let got := describe r.result
          let ok := got.startsWith expected
          IO.println s!"  {if ok then "ok  " else "FAIL"} {name}: {got}"
          unless r.output.isEmpty do
            -- one line of program output prints as a string, a stuck-state
            -- diagnosis prints as the lines `ccomp` would have written
            let lines := (r.output.splitOn "\n").filter (fun l => !l.isEmpty)
            if lines.length ≤ 1 then IO.println s!"        stdout: {repr r.output}"
            else for l in lines do IO.println s!"        {l}"
          unless r.events.isEmpty do
            IO.println s!"        events: \
              {", ".intercalate (r.events.map (Interp.stringOfEvent (NameTable.ofList [])))}"
          return ok

/-- How many different reductions the busiest state offers: the concrete face
    of CompCert C's unspecified evaluation order. -/
def countReducts (p : Errors.res Csyntax.program) : Option Nat := do
  let .OK p := p | none
  let (ge, s0) ← Cexec.do_initial_state p
  let E := Interp.mkExecCtx ge
  let w := Interp.mkWorld E Mem.empty
  let rec go (fuel : Nat) (s : Csem.state) (best : Nat) : Nat :=
    match fuel with
    | 0 => best
    | fuel + 1 =>
        let l := Cexec.do_step E w s
        match l with
        | [] => best
        | .TR _ _ s' :: _ => go fuel s' (max best l.length)
  some (go 100 s0 0)

def runExamples : IO Unit := do
  IO.println "CompCert C interpreter, ported to Lean 4 -- example runs"
  let mut allOk := true
  allOk := (← runExample "arith      (2 + 3*4)" Examples.arith "exit 14") && allOk
  allOk := (← runExample "fact       (5!)" Examples.fact "exit 120") && allOk
  allOk := (← runExample "call       (add 20 22)" Examples.call "exit 42") && allOk
  allOk := (← runExample "array      (a[0]+a[1]+a[2])" Examples.array "exit 6") && allOk
  allOk := (← runExample "struct     (p.x + p.y)" Examples.structf "exit 7") && allOk
  allOk := (← runExample "printf     (hello %d)" Examples.hello "exit 0") && allOk
  allOk := (← runExample "nullDeref  (*(int*)0)" Examples.nullDeref "UNDEFINED") && allOk
  match countReducts Examples.twoRedexes with
  | some n =>
      let ok := n == 2
      IO.println s!"  {if ok then "ok  " else "FAIL"} nondeterminism: \
        (1+2)+(3+4) offers {n} concurrent reducts"
      allOk := ok && allOk
  | none => IO.println "  FAIL nondeterminism: could not build initial state"; allOk := false
  IO.println (if allOk then "all examples behave as expected" else "SOME EXAMPLES FAILED")

/-! ## Running an exported program -/

structure Options where
  /-- `Interp.ml`'s `trace`: 0 quiet, 1 events, 2 full trace. -/
  trace : Nat := 1
  /-- `-canonical-trace`: unbounded margin and no box limit, so the trace is
      never wrapped and never elided. -/
  canonical : Bool := false
  mode : Interp.Mode := .First
  fuel : Nat := 100000000
  /-- Report a recognised class of divergence from `ccomp` on stderr. -/
  divergenceReport : Bool := false
  file : Option String := none

def parseArgs : List String → Except String Options
  | [] => .ok {}
  | "-trace" :: rest => do let o ← parseArgs rest; return { o with trace := 2 }
  | "-canonical-trace" :: rest => do
      let o ← parseArgs rest; return { o with trace := 2, canonical := true }
  | "-quiet" :: rest => do let o ← parseArgs rest; return { o with trace := 0 }
  | "-all" :: rest => do let o ← parseArgs rest; return { o with mode := .All }
  | "-random" :: rest => do let o ← parseArgs rest; return { o with mode := .Random }
  | "-divergence-report" :: rest => do
      let o ← parseArgs rest; return { o with divergenceReport := true }
  | "-fuel" :: n :: rest => do
      let some k := n.toNat? | .error s!"bad -fuel argument '{n}'"
      let o ← parseArgs rest; return { o with fuel := k }
  | a :: rest =>
      if a.startsWith "-" then .error s!"unknown option '{a}'"
      else do let o ← parseArgs rest
              if o.file.isSome then .error "at most one input file"
              else return { o with file := some a }

/-- Write the program's output as *bytes*.

A C string is read out of memory byte by byte into a Lean `String`, one `Char`
per byte, so that `printf` returns the right byte count.  Printing it with
`IO.print` would then re-encode every byte >= 128 as two UTF-8 bytes, which is
not what the program wrote.  Every `Char` here came from a single byte, so the
inverse is exact. -/
def writeRawOutput (s : String) : IO Unit := do
  if s.isEmpty then return
  let bytes := ByteArray.mk (s.toList.map (fun c => UInt8.ofNat (c.toNat % 256))).toArray
  let out ← IO.getStdout
  out.write bytes
  out.flush

/-- Exit code, mirroring `ccomp -interp`: the program's own code on normal
    termination, 126 on undefined behaviour or on a bad entry point, 2 on a
    loading error. -/
def runFile (o : Options) (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  match Load.loadString text with
  | .error msg => IO.eprintln s!"{path}: {msg}"; return 2
  | .ok lp =>
      match Interp.runNamed lp.prog (NameTable.ofList lp.names) o.mode o.fuel o.trace
              o.canonical with
      | .error f =>
          if f.onStderr then IO.eprintln f.message else IO.println f.message
          return 126
      | .ok r =>
          writeRawOutput r.output
          if o.divergenceReport then
            if let some d := r.divergence then IO.eprintln (Interp.divergenceReport d)
          -- with `-trace` the rules are already interleaved in `r.output`,
          -- exactly where `explore_one` prints them
          match r.result with
          | .Terminated code _ => return UInt32.ofNat (Wrd.unsigned code).toNat
          | .Stuck _ _ => return 126
          | .OutOfFuel n => IO.eprintln s!"ERROR: step limit reached ({n} steps)"; return 125
          | .Explored _ _ stuck =>
              IO.println (describe r.result)
              return (if stuck then 126 else 0)

def main (argv : List String) : IO UInt32 := do
  if argv.isEmpty then runExamples; return 0
  match parseArgs argv with
  | .error msg => IO.eprintln msg; return 2
  | .ok o =>
      match o.file with
      | none => IO.eprintln "no input file"; return 2
      | some f => runFile o f
