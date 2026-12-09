import CompCert.lib.Floats
import CompCert.lib.Integers

/-! Lean-only module (`CompCert/lean/exec/`, CONVENTIONS §1). It has no Rocq counterpart: the C
`printf` conversions of the OCaml interpreter `driver/Interp.ml` (OCaml code, not Rocq). Untrusted,
outside the theorem. -/

/-!
# C `printf` conversions

`driver/Interp.ml` formats one conversion by calling out to the OCaml runtime:

```ocaml
external format_float: string -> float -> string = "caml_format_float"
external format_int32: string -> int32 -> string = "caml_int32_format"
external format_int64: string -> int64 -> string = "caml_int64_format"
```

Those three primitives hand the format straight to the C library's `snprintf`,
so what `ccomp -interp` prints is exactly what C's `printf` prints.  This module
reimplements that: the flags `- + space # 0`, a field width, a precision, and
the conversions `d i u o x X c` (integers) and `f e E g G a` (floats).

Floats are converted **exactly**: a `CFloat` is `mant * 2^exp` with `mant` and
`exp` integers, so the decimal digits are obtained by exact `Nat` arithmetic and
rounded to nearest, ties to even -- the same result as glibc, which is also
correctly rounded.
-/

namespace CompCert
namespace CFormat

/-! ## Small string helpers -/

private def digitChars : Array Char :=
  #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']

private partial def natToBaseAux (n base : Nat) (upper : Bool) (acc : List Char) : List Char :=
  if n == 0 then acc
  else
    let d := digitChars[n % base]!
    natToBaseAux (n / base) base upper ((if upper then d.toUpper else d) :: acc)

/-- The digits of `n` in the given base; `0` prints as `"0"`. -/
def natToBase (n base : Nat) (upper : Bool) : String :=
  if n == 0 then "0" else String.ofList (natToBaseAux n base upper [])

/-- The first `n` characters of `s` (all our strings are ASCII). -/
def strTake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- All but the first `n` characters of `s`. -/
def strDrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def leftPad (s : String) (n : Nat) (c : Char) : String :=
  if s.length ≥ n then s else String.ofList (List.replicate (n - s.length) c) ++ s

def rightPad (s : String) (n : Nat) (c : Char) : String :=
  if s.length ≥ n then s else s ++ String.ofList (List.replicate (n - s.length) c)

/-! ## Conversion specifications -/

/-- A parsed `%`-conversion: `%[flags][width][.precision]conv`. -/
structure Spec where
  minus : Bool := false
  plus : Bool := false
  space : Bool := false
  hash : Bool := false
  zero : Bool := false
  width : Nat := 0
  prec : Option Nat := none
  conv : Char := 'd'
  deriving Inhabited

private def digitsValue (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- Parse `"%-08.3"` ++ `"d"`, the string `Interp.ml` builds as `flags ^ conv`. -/
def parseSpec (s : String) : Spec :=
  let cs := match s.toList with | '%' :: r => r | r => r
  let rec flags (cs : List Char) (sp : Spec) : List Char × Spec :=
    match cs with
    | '-' :: r => flags r { sp with minus := true }
    | '+' :: r => flags r { sp with plus := true }
    | ' ' :: r => flags r { sp with space := true }
    | '#' :: r => flags r { sp with hash := true }
    | '0' :: r => flags r { sp with zero := true }
    | r => (r, sp)
  let (cs, sp) := flags cs {}
  let (wd, cs) := cs.span Char.isDigit
  let sp := { sp with width := digitsValue wd }
  let (sp, cs) :=
    match cs with
    | '.' :: r => let (pd, r') := r.span Char.isDigit
                  ({ sp with prec := some (digitsValue pd) }, r')
    | r => (sp, r)
  match cs with
  | [c] => { sp with conv := c }
  | c :: _ => { sp with conv := c }
  | [] => sp

/-- Pad with spaces to the field width, on the right if the `-` flag is set. -/
def applyWidth (sp : Spec) (s : String) : String :=
  if sp.minus then rightPad s sp.width ' ' else leftPad s sp.width ' '

/-- Pad to the field width, honouring the `0` flag (which pads *after* the sign
    and any `0x` prefix). -/
def applyWidthSigned (sp : Spec) (pre body : String) (allowZero : Bool) : String :=
  let s := pre ++ body
  if s.length ≥ sp.width then s
  else if sp.minus then rightPad s sp.width ' '
  else if sp.zero && allowZero then pre ++ leftPad body (sp.width - pre.length) '0'
  else leftPad s sp.width ' '

/-! ## Integer conversions -/

/-- `caml_int32_format` / `caml_int64_format`, i.e. C's `%d %i %u %o %x %X %c`.
    `neg` and `mag` are the sign and magnitude the conversion asked for
    (unsigned conversions pass `neg = false`). -/
def formatInteger (sp : Spec) (neg : Bool) (mag : Nat) : String :=
  if sp.conv == 'c' then
    applyWidth sp (String.singleton (Char.ofNat (mag % 256)))
  else
    let base := match sp.conv with
                | 'o' => 8 | 'x' | 'X' => 16 | _ => 10
    let upper := sp.conv == 'X'
    let digits := if mag == 0 && sp.prec == some 0 then "" else natToBase mag base upper
    let digits := match sp.prec with
                  | some p => leftPad digits p '0'
                  | none => digits
    let digits := if sp.hash && base == 8 && !digits.startsWith "0" then "0" ++ digits else digits
    let pre :=
      if sp.hash && base == 16 && mag != 0 then (if upper then "0X" else "0x") else ""
    let sign := if base != 10 then ""
                else if neg then "-"
                else if sp.plus then "+"
                else if sp.space then " " else ""
    applyWidthSigned sp (sign ++ pre) digits sp.prec.isNone

/-! ## Floats

A `CFloat` is decomposed into `(-1)^neg * mant * 2^exp` with `mant : Nat`. -/

inductive FloatKind where
  | Finite | Inf | NaN
  deriving Repr, DecidableEq, Inhabited

structure FloatParts where
  neg : Bool
  kind : FloatKind
  mant : Nat
  exp : Int
  deriving Inhabited

def floatParts (x : CFloat) : FloatParts :=
  let bits := x.bits.toNat
  let neg := bits >>> 63 == 1
  let e := (bits >>> 52) &&& 2047
  let frac := bits &&& ((1 <<< 52) - 1)
  if e == 2047 then
    { neg := neg, kind := if frac == 0 then .Inf else .NaN, mant := 0, exp := 0 }
  else if e == 0 then
    { neg := neg, kind := .Finite, mant := frac, exp := -1074 }
  else
    { neg := neg, kind := .Finite, mant := frac + (1 <<< 52), exp := (e : Int) - 1075 }

/-- `round (m * 2^e2 * 10^p)`, to nearest, ties to even.  Exact. -/
def scaledRound (m : Nat) (e2 : Int) (p : Int) : Nat :=
  let num : Nat := m * (if e2 ≥ 0 then 2 ^ e2.toNat else 1) * (if p ≥ 0 then 10 ^ p.toNat else 1)
  let den : Nat := (if e2 < 0 then 2 ^ (-e2).toNat else 1) * (if p < 0 then 10 ^ (-p).toNat else 1)
  let q := num / den
  let r := num % den
  if 2 * r > den then q + 1
  else if 2 * r == den then (if q % 2 == 1 then q + 1 else q)
  else q

/-- `m * 2^e2 >= 10^k`, decided exactly. -/
private def geqPow10 (m : Nat) (e2 : Int) (k : Int) : Bool :=
  let lhs : Nat := m * (if e2 ≥ 0 then 2 ^ e2.toNat else 1) * (if k < 0 then 10 ^ (-k).toNat else 1)
  let rhs : Nat := (if e2 < 0 then 2 ^ (-e2).toNat else 1) * (if k ≥ 0 then 10 ^ k.toNat else 1)
  lhs ≥ rhs

private partial def decExpAux (m : Nat) (e2 : Int) (k : Int) : Int :=
  if !geqPow10 m e2 k then decExpAux m e2 (k - 1)
  else if geqPow10 m e2 (k + 1) then decExpAux m e2 (k + 1)
  else k

/-- The `k` with `10^k <= m * 2^e2 < 10^(k+1)`; `m` must not be zero. -/
def decExp (m : Nat) (e2 : Int) : Int :=
  decExpAux m e2 (Int.fdiv (((Nat.log2 m : Int) + e2) * 30103) 100000)

/-- C's `%f` body (no sign): `p` digits after the point. -/
def fixedString (m : Nat) (e2 : Int) (p : Nat) (hash : Bool) : String :=
  let s := leftPad (toString (scaledRound m e2 (p : Int))) (p + 1) '0'
  let cut := s.length - p
  if p == 0 then (if hash then s ++ "." else s)
  else strTake s cut ++ "." ++ strDrop s cut

/-- The decimal exponent and the `p+1` significant digits used by `%e`. -/
def expParts (m : Nat) (e2 : Int) (p : Nat) : Int × Nat :=
  if m == 0 then (0, 0)
  else
    let k := decExp m e2
    let n := scaledRound m e2 ((p : Int) - k)
    if n ≥ 10 ^ (p + 1) then (k + 1, scaledRound m e2 ((p : Int) - (k + 1))) else (k, n)

/-- C's `%e` body (no sign). -/
def expString (m : Nat) (e2 : Int) (p : Nat) (upper hash : Bool) : String :=
  let (k, n) := expParts m e2 p
  let s := leftPad (toString n) (p + 1) '0'
  let mant := if p == 0 then (if hash then s ++ "." else s) else strTake s 1 ++ "." ++ strDrop s 1
  mant ++ (if upper then "E" else "e") ++ (if k < 0 then "-" else "+")
       ++ leftPad (toString k.natAbs) 2 '0'

/-- Drop the trailing zeros of the fractional part, and the point if it is left
    bare -- what `%g` does unless the `#` flag is given. -/
def stripTrailingZeros (s : String) : String :=
  let (mant, suffix) :=
    match s.toList.findIdx? (fun c => c == 'e' || c == 'E') with
    | some i => (strTake s i, strDrop s i)
    | none => (s, "")
  if !(mant.toList.contains '.') then s
  else
    let mant := (mant.toList.reverse.dropWhile (· == '0')).reverse
    let mant := match mant with | '.' :: _ => [] | _ => mant
    let mant := if mant.getLast? == some '.' then mant.dropLast else mant
    String.ofList mant ++ suffix

/-- C's `%g` body (no sign). -/
def gString (m : Nat) (e2 : Int) (prec : Nat) (upper hash : Bool) : String :=
  let p := if prec == 0 then 1 else prec
  let x := (expParts m e2 (p - 1)).1
  let s := if x ≥ -4 && x < (p : Int) then fixedString m e2 ((p : Int) - 1 - x).toNat hash
           else expString m e2 (p - 1) upper hash
  if hash then s else stripTrailingZeros s

/-- C's `%a` body (no sign): a hexadecimal float. -/
def hexString (m : Nat) (e2 : Int) (prec : Option Nat) (upper hash : Bool) : String :=
  let hx := fun (s : String) => if upper then s.toUpper else s
  let (lead, frac, k) :=
    if m == 0 then (0, 0, (0 : Int))
    else if m ≥ (1 <<< 52) then (1, m - (1 <<< 52), e2 + 52)   -- normal: 1.frac * 2^k
    else (0, m, (-1022 : Int))                                  -- subnormal: 0.frac * 2^-1022
  -- `frac` holds 52 bits, i.e. 13 hexadecimal digits.
  let (lead, digits) :=
    match prec with
    | none =>
        let ds := (leftPad (natToBase frac 16 false) 13 '0').toList
        (lead, String.ofList (ds.reverse.dropWhile (· == '0')).reverse)
    | some p =>
        if p ≥ 13 then (lead, rightPad (leftPad (natToBase frac 16 false) 13 '0') p '0')
        else
          let shift := 4 * (13 - p)
          let q := frac >>> shift
          let r := frac - (q <<< shift)
          let half := 1 <<< (shift - 1)
          let q := if r > half || (r == half && q % 2 == 1) then q + 1 else q
          if q ≥ (1 <<< (4 * p)) then (lead + 1, if p == 0 then "" else leftPad "" p '0')
          else (lead, if p == 0 then "" else leftPad (natToBase q 16 false) p '0')
  let point := if digits.isEmpty then (if hash then "." else "") else "." ++ digits
  hx "0x" ++ toString lead ++ hx point ++ hx "p"
    ++ (if k < 0 then "-" else "+") ++ toString k.natAbs

/-- `caml_format_float`, i.e. C's `%f %e %E %g %G %a`. -/
def formatFloat (sp : Spec) (x : CFloat) : String :=
  let fp := floatParts x
  let upper := sp.conv == 'E' || sp.conv == 'G' || sp.conv == 'A' || sp.conv == 'F'
  let sign := if fp.neg then "-" else if sp.plus then "+" else if sp.space then " " else ""
  match fp.kind with
  | .NaN => applyWidth sp (sign ++ (if upper then "NAN" else "nan"))
  | .Inf => applyWidth sp (sign ++ (if upper then "INF" else "inf"))
  | .Finite =>
      let body :=
        match sp.conv with
        | 'e' | 'E' => expString fp.mant fp.exp (sp.prec.getD 6) upper sp.hash
        | 'g' | 'G' => gString fp.mant fp.exp (sp.prec.getD 6) upper sp.hash
        | 'a' | 'A' => hexString fp.mant fp.exp sp.prec upper sp.hash
        | _ => fixedString fp.mant fp.exp (sp.prec.getD 6) sp.hash
      applyWidthSigned sp sign body true

/-! ## The entry points used by the driver -/

def formatInt32 (spec : String) (n : I32) : String :=
  let sp := parseSpec spec
  match sp.conv with
  | 'd' | 'i' => let v := Wrd.signed n
                 formatInteger sp (v < 0) v.natAbs
  | _ => formatInteger sp false (Wrd.unsigned n).toNat

def formatInt64 (spec : String) (n : I64) : String :=
  let sp := parseSpec spec
  match sp.conv with
  | 'd' | 'i' => let v := Wrd.signed n
                 formatInteger sp (v < 0) v.natAbs
  | _ => formatInteger sp false (Wrd.unsigned n).toNat

def formatFloatSpec (spec : String) (x : CFloat) : String :=
  formatFloat (parseSpec spec) x

/-- OCaml's `%.15F`, which `Interp.ml` uses to print floats in observable
    events: `%.15g`, then a `.` if the result would otherwise not look like a
    float, and OCaml's own names for the special values. -/
def ocamlF15 (x : CFloat) : String :=
  let fp := floatParts x
  match fp.kind with
  | .NaN => "nan"
  | .Inf => if fp.neg then "neg_infinity" else "infinity"
  | .Finite =>
      let s := (if fp.neg then "-" else "") ++ gString fp.mant fp.exp 15 false false
      if s.toList.any (fun c => c == '.' || c == 'e' || c == 'E' || c == 'n' || c == 'i')
      then s else s ++ "."

end CFormat
end CompCert
