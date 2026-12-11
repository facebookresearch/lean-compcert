/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-                Xavier Leroy, INRIA Paris                            -/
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

-- Lean port of CompCert 3.17 lib/Decidableplus.v; differences: see docs/mirror/ADAPTATIONS.md

/-! This library provides type classes and tactics to decide logical
  propositions by reflection into computable Boolean equalities.
  It extends the `DecidableClass` module from the standard library
  of Coq 8.5 with more instances of decidable properties, including
  universal and existential quantification over finite types. -/

/-! Stub (CONVENTIONS §1; docs/mirror/EXCEPTIONS.md row `stub`): this file has no Lean content. Lean
core's `Decidable` class and the `decide` tactic play the role of this file's type classes and
reflection tactics: the port uses Lean's instances (connectives, bounded quantifiers) directly. -/
