/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-          Jacques-Henri Jourdan, INRIA Paris-Rocquencourt            -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.

import CompCert.lib.Coqlib

-- Lean port of CompCert 3.17 lib/IEEE754_extra.v; differences: see docs/mirror/ADAPTATIONS.md

/-!
Additional operations and proofs about IEEE-754 binary
floating-point numbers, on top of the Flocq library.

**Lean: stub, except `int_round_odd`.** `IEEE754_extra.v` extends Flocq's `binary_float prec emax` (real-number
semantics `B2R`, `round`, `bpow`, `Bconv`, `BofZ`, `ZofB`, `ZofB_range`, `Bexact_inverse`, ...).
The port has no Flocq (Lean core only, no external dependency) and keeps CompCert's floats as their
IEEE bit patterns (maintainer decision, `docs/mirror/ADAPTATIONS.md` "Floats"): the operations of
this file that `lib/Floats.v` uses are written over the bit patterns in `CompCert/lib/Floats.lean`
(e.g. `ZofB` and `ZofB_range` are `Float.truncToInt` and `Float.truncToIntRange`, `BofZ` goes through
Lean's IEEE model `Float.ofInt`, `Bexact_inverse` is `Float.exactInverseBits`, `Bconv` is the
bit-level `Float.to_single`/`Float.of_single`). Its theorems are about the real-number semantics
of Flocq and have no counterpart without it. `lib/Floats.lean` imports this module as Rocq's
`Floats.v` does. The one declaration ported is `int_round_odd`, a pure `Z` definition (rounding of
an integer to odd at bit `p`), the subject of `Floats.v`'s `Float32.int_round_odd_plus`.
The port's stand-ins for ZArith (`zdiv`, `zmod`, `two_p`, `Z.odd`) are in Coqlib's prelude
(CONVENTIONS P7), hence the import of `lib/Coqlib`.
-/

namespace CompCert.IEEE754_extra

open Coqlib

section Extra_ops

/- Rocq: the declarations of the section before `int_round_odd` (over Flocq's `binary_float prec
emax`) are not ported (module doc). -/

/-- Lean: Rocq's `2^p` (`Z.pow`, `0` for `p < 0`) is `two_p p`; `x / 2^p`, `x mod 2^p` are `zdiv`,
`zmod` (A7). -/
def int_round_odd (x : Int) (p : Int) : Int :=
  (if (zmod x (two_p p) == 0) || Z.odd (zdiv x (two_p p)) then zdiv x (two_p p)
   else zdiv x (two_p p) + 1) * two_p p

/- Rocq: the declarations of the section after `int_round_odd` (`Zrnd_odd_int`, ...) and the
sections `Conversions` and `Compose_Conversions` are not ported (module doc). -/

end Extra_ops

end CompCert.IEEE754_extra
