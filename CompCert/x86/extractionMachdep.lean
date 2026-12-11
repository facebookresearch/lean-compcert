/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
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

-- Lean port of CompCert 3.17 x86/extractionMachdep.v; differences: see docs/mirror/ADAPTATIONS.md

/- Additional extraction directives specific to the x86-64 port -/

/-! Stub (CONVENTIONS §1; docs/mirror/EXCEPTIONS.md row `stub`): this file has no Lean content. Rocq
extraction directives (`Extract Constant`) for the OCaml compiler; they have no logical content and
Lean has no extraction. The port's counterparts are ordinary definitions (e.g. `Archi.win64`). -/
