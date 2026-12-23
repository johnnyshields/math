/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CellOnlyAdmissionOfCases
import SkewRestorationClock.Cell.P4Admit

/-!
# The routes of `prop:admission` at the cell of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`) at the cell `p4Cell` of the mate `p4Src` (the component `[8, 13]`).

`p4Cell_hopRoute`: `HopRoute` holds with the heights `H(1) = H(3) = 1` and the operator condition
`π (A - T)|_{R_0} = 0` (`Cell.p4Cell_heights`, `Cell.p4Cell_hop`).  `p4Cell_routes`: hence `CellRoutes` holds, and
`p4Cell_admits_of_routes` recovers the legal mark through `admits_of_routes`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Cell

theorem p4Cell_hopRoute : HopRoute p4Cell 4 1 :=
  ⟨p4Cell_heights.1, p4Cell_heights.2, p4Cell_hop⟩

theorem p4Cell_routes : CellRoutes p4Src p4Mate 4 1 p4Cell :=
  Or.inr (Or.inr p4Cell_hopRoute)

theorem p4Cell_admits_of_routes : AdmitsLegalMark 4 1 p4Cell.cells :=
  admits_of_routes (P₁ := p4Src) (P₂ := p4Mate) p4Cell (by norm_num) (by norm_num) p4Cell_span
    p4Cell_routes

end SkewRestorationClock.Grid
