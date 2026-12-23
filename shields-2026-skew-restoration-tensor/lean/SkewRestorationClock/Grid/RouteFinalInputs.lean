/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RouteFinalInputs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.RouteFinalSums
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Grid.FreeHeadsBetweenChart
import SkewRestorationClock.Domino.SplitRestReduced
import SkewRestorationClock.Domino.SplitRestWeak
import SkewRestorationClock.Grid.FreeHeadNativeFlags
import SkewRestorationClock.Compensation.Comp2ThinBranch
import SkewRestorationClock.Domino.SourceCornerLocal
import SkewRestorationClock.Compensation.Comp2RouteNoThin

/-!
# `thm:pitch` from four named statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Marked compositions of Schur-equivalent
skew diagrams at a given pitch» (`thm:pitch`).

The route inputs of `thm:pitch` are reduced to four statements: `RibbonSplitRest` (the neighbor
identity and the two forms of `eq:self` on actual boards, `lem:neighbors`, `lem:transverse`),
`PropAdmission` (`prop:admission` at positive width; `NonribbonPrivate` and the sandwich of the
cell components follow from it by the induction), `FreeHeadNative` (the initial inclusion and
`eq:free-first` at a free head) and `NonribbonThinIncl` (the thin heads of the mate).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

/-- **`thm:pitch` from `RibbonSplitRest`, `PropAdmission`, `FreeHeadNative` and
`NonribbonThinIncl`.** -/
theorem thmPitch_of_four_inputs (hr : Domino.RibbonSplitRest) (hadm : Grid.PropAdmission)
    (hN : Grid.FreeHeadNative) (hI : NonribbonThinIncl) : ThmPitch :=
  thmPitch_of_route_inputs_sums hr
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm)) hI
    (Grid.nonribbon_headLayoutP_of_native hadm hN)

/-- **The same with `RibbonNeighborRest` in place of `RibbonSplitRest`.**  Of the three
conjuncts of `RibbonSplitRest` only the neighbor identity at some windows remains. -/
theorem thmPitch_of_neighbor_inputs (hn : Domino.RibbonNeighborRest) (hadm : Grid.PropAdmission)
    (hN : Grid.FreeHeadNative) (hI : NonribbonThinIncl) : ThmPitch :=
  thmPitch_of_four_inputs (Domino.ribbonSplitRest_of_neighbor hn) hadm hN hI

/-- **The same with `RibbonNeighborBoth` in place of `RibbonNeighborRest`.**  Only the neighbor
identity at a window with both mate corners nonzero and `δ ≠ 0` remains of the spanning branch of
`RibbonSelIncl`. -/
theorem thmPitch_of_neighborBoth_inputs (hb : Domino.RibbonNeighborBoth)
    (hadm : Grid.PropAdmission) (hN : Grid.FreeHeadNative) (hI : NonribbonThinIncl) :
    ThmPitch :=
  thmPitch_of_route_inputs (Domino.ribbonSelIncl_of_neighborBoth_final hb)
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm)) hI
    (Grid.nonribbon_headLayoutP_of_native hadm hN)

/-- **The same with `FreeHeadIsNative` (the head of a free window is one of the two neutral
choices) in place of `FreeHeadNative`.** -/
theorem thmPitch_of_isNative_inputs (hn : Domino.RibbonNeighborRest) (hadm : Grid.PropAdmission)
    (hN : Grid.FreeHeadIsNative) (hI : NonribbonThinIncl) : ThmPitch :=
  thmPitch_of_route_inputs
    (Domino.ribbonSelIncl_of_sums_final (Domino.ribbonSplitRest_of_neighbor hn))
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm)) hI
    (Grid.nonribbon_headLayoutP_of_isNative hadm hN)

/-- **`thm:pitch` from the four remaining statements.**  `RibbonNeighborBoth` (the neighbor
identity at a window with both mate corners nonzero), `PropAdmission` (`prop:admission` at
positive width), `FreeHeadIsNative` (a free head is one of the two neutral choices) and
`ThinBranchBNative` (the thin heads with both source corners zero are native). -/
theorem thmPitch_of_remaining_inputs (hb : Domino.RibbonNeighborBoth) (hadm : Grid.PropAdmission)
    (hN : Grid.FreeHeadIsNative) (hB : Domino.ThinBranchBNative) : ThmPitch :=
  thmPitch_of_route_inputs (Domino.ribbonSelIncl_of_neighborBoth_final hb)
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm))
    (nonribbonThinIncl_of_branchB hB) (Grid.nonribbon_headLayoutP_of_isNative hadm hN)

/-- **`thm:pitch` from three statements.**  The spanning branch of `RibbonSelIncl` is a theorem
(`Domino.ribbonSelIncl_final`); what remains is `PropAdmission` (`prop:admission` at positive
width), `FreeHeadIsNative` (a free head is one of the two neutral choices) and `ThinBranchBNative`
(the thin heads with both source corners zero are native). -/
theorem thmPitch_of_three_inputs (hadm : Grid.PropAdmission) (hN : Grid.FreeHeadIsNative)
    (hB : Domino.ThinBranchBNative) : ThmPitch :=
  thmPitch_of_route_inputs Domino.ribbonSelIncl_final
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm))
    (nonribbonThinIncl_of_branchB hB) (Grid.nonribbon_headLayoutP_of_isNative hadm hN)

/-- **`thm:pitch` from two statements.**  The spanning branch of `RibbonSelIncl` is a theorem
(`Domino.ribbonSelIncl_final`) and `NonribbonThinIncl` is not a separate input
(`thmPitch_of_route_inputs_noThin`): what remains is `PropAdmission` (`prop:admission` at positive
width) and `FreeHeadIsNative` (a free head of the mate is one of the two neutral choices). -/
theorem thmPitch_of_two_inputs (hadm : Grid.PropAdmission) (hN : Grid.FreeHeadIsNative) :
    ThmPitch :=
  thmPitch_of_route_inputs_noThin Domino.ribbonSelIncl_final
    (Grid.nonribbonPrivate_of_induction (Grid.cellOnlyAdmission_of_propAdmission hadm))
    (Grid.nonribbon_headLayoutP_of_isNative hadm hN)

end SkewRestorationClock.Ribbon
