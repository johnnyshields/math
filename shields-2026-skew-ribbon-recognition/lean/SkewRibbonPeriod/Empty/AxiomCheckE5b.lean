-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/AxiomCheckE5b.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.Windows
import SkewRibbonPeriod.Empty.ZeroRemainderArith
import SkewRibbonPeriod.Empty.ZeroRemainderRibbons
import SkewRibbonPeriod.Empty.RestoredSets

/-!
# Axiom footprint guards for the ribbon dictionary and the zero-remainder arithmetic
-/

/-- info: 'SkewRibbonPeriod.card_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_ribCells

/-- info: 'SkewRibbonPeriod.isSkew_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSkew_ribCells

/-- info: 'SkewRibbonPeriod.isEdgeConnected_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isEdgeConnected_ribCells

/-- info: 'SkewRibbonPeriod.no_two_by_two_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.no_two_by_two_ribCells

/-- info: 'SkewRibbonPeriod.isRibbon_ribbonOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isRibbon_ribbonOf

/-- info: 'SkewRibbonPeriod.ribCells_nearConcat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribCells_nearConcat

/-- info: 'SkewRibbonPeriod.rowCols_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowCols_ribCells

/-- info: 'SkewRibbonPeriod.rowLength_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowLength_ribCells

/-- info: 'SkewRibbonPeriod.rowOverlap_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowOverlap_ribCells

/-- info: 'SkewRibbonPeriod.rowSet_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowSet_ribCells

/-- info: 'SkewRibbonPeriod.topRow_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.topRow_ribCells

/-- info: 'SkewRibbonPeriod.numRows_ribCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.numRows_ribCells

/-- info: 'SkewRibbonPeriod.cellSchur_ribbonOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_ribbonOf

/-- info: 'SkewRibbonPeriod.zeta_of_g_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeta_of_g_zero

/-- info: 'SkewRibbonPeriod.width_ge_of_dvd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_ge_of_dvd

/-- info: 'SkewRibbonPeriod.not_between_of_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_between_of_dvd

/-- info: 'SkewRibbonPeriod.window_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_length

/-- info: 'SkewRibbonPeriod.window_ge_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_ge_periods

/-- info: 'SkewRibbonPeriod.window_ge_periods_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_ge_periods_mul

/-- info: 'SkewRibbonPeriod.area_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.area_lt

/-- info: 'SkewRibbonPeriod.bits_eq_of_height_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.bits_eq_of_height_one

/-- info: 'SkewRibbonPeriod.ribbon_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ribbon_schur_eq

/-- info: 'SkewRibbonPeriod.cellSchur_ribbonOf_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_ribbonOf_reverse

/-- info: 'SkewRibbonPeriod.rowMultiset_of_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowMultiset_of_getD

/-- info: 'SkewRibbonPeriod.restoredSet_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.restoredSet_bounds

/-- info: 'SkewRibbonPeriod.zeta_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.zeta_ribbon

/-- info: 'SkewRibbonPeriod.heights_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.heights_row

/-- info: 'SkewRibbonPeriod.standingF_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.standingF_windows

/-- info: 'SkewRibbonPeriod.colLabels_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colLabels_ribbon

/-- info: 'SkewRibbonPeriod.rowLabels_ribbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowLabels_ribbon
