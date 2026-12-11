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

-- Lean port of CompCert 3.17 lib/BoolEqual.v; differences: see docs/mirror/ADAPTATIONS.md

/-! Tactics to generate Boolean-valued equalities -/

/-! Stub (CONVENTIONS §1; docs/mirror/EXCEPTIONS.md row `stub`): this file has no Lean content. This
file only defines Rocq tactics that generate Boolean equalities over inductive types. Lean derives
them (`deriving DecidableEq`, `deriving BEq`), and the port uses the derived instances (e.g.
`x86/Op`'s `eq_condition`, `eq_operation`). -/
