-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/AxiomCheckF3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Hat.Main
import SkewRibbonPeriod.Coincident.Hat.Window
import SkewRibbonPeriod.Coincident.Hat.Gauge
import SkewRibbonPeriod.Coincident.Entry.HatPhase
import SkewRibbonPeriod.Coincident.Entry.Exit
import SkewRibbonPeriod.Coincident.Entry.CornerHat
import SkewRibbonPeriod.Coincident.Entry.Grading
import SkewRibbonPeriod.Coincident.Entry.FlagCount
import SkewRibbonPeriod.Coincident.Entry.BandInverse
import SkewRibbonPeriod.Coincident.Entry.TopDerivation
import SkewRibbonPeriod.Coincident.Entry.CofactorTrace

/-!
# Axiom guards for the full-hat gauge

Pins the axiom footprint of the theorems of `SkewRibbonPeriod.Coincident.Hat` (`lem:hat-dual`) and
`SkewRibbonPeriod.Coincident.Entry` (`lem:coincident-reader`, `prop:one-coincident`).

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.Coincident.Hat.mem_hatMarkWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.mem_hatMarkWindow

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_cell_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_cell_range

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_nonempty_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_nonempty_rows

/-- info: 'SkewRibbonPeriod.Coincident.Hat.exists_phases_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.exists_phases_a

/-- info: 'SkewRibbonPeriod.Coincident.Hat.mem_dual_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.mem_dual_W

/-- info: 'SkewRibbonPeriod.Coincident.Hat.mem_dual_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.mem_dual_upper

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_isNonemptyMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_isNonemptyMark

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_isWellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_isWellFormed

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_isMaximal

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_removal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_removal_lower

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_removal_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_removal_upper

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_removalsConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_removalsConnected

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_hat_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_hat_middle

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_noHatAdjacency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_noHatAdjacency

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_isNarrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_isNarrow

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_isLegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_isLegal

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_dual_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_dual_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_inverse

/-- info: 'SkewRibbonPeriod.Coincident.Hat.numRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.numRows_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.numRows_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.numRows_hat

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_not_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_not_cellSchur_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.dual_hat_not_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.dual_hat_not_cellSchur_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hatMark_eq_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hatMark_eq_window

/-- info: 'SkewRibbonPeriod.Coincident.Hat.mem_periodicUnion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.mem_periodicUnion_iff

/-- info: 'SkewRibbonPeriod.Coincident.Hat.compose_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.compose_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.cellSchur_dual_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.cellSchur_dual_W

/-- info: 'SkewRibbonPeriod.Coincident.Hat.cellSchur_hatMarkFin_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.cellSchur_hatMarkFin_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.middle_private_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.middle_private_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hat_middle_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hat_middle_orig

/-- info: 'SkewRibbonPeriod.Coincident.Hat.hatMiddleFin_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.hatMiddleFin_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.cellSchur_hatMiddleFin_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.cellSchur_hatMiddleFin_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.numRows_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.numRows_antitranspose

/-- info: 'SkewRibbonPeriod.Coincident.Hat.numCols_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.numCols_antitranspose

/-- info: 'SkewRibbonPeriod.Coincident.Hat.componentT_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.componentT_dual

/-- info: 'SkewRibbonPeriod.Coincident.Hat.phaseS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.phaseS_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.phaseT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.phaseT_eq

/-- info: 'SkewRibbonPeriod.Coincident.Hat.offsets_of_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.offsets_of_phases

/-- info: 'SkewRibbonPeriod.Coincident.Hat.fullSpanHat_of_phase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Coincident.Hat.fullSpanHat_of_phase_le

/-- info: 'SkewRibbonPeriod.gPeriodicOn_of_two_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gPeriodicOn_of_two_periods

/-- info: 'SkewRibbonPeriod.coincident_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_tail

/-- info: 'SkewRibbonPeriod.ReaderData.two_A_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.two_A_le

/-- info: 'SkewRibbonPeriod.ReaderData.two_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.two_B_le

/-- info: 'SkewRibbonPeriod.ReaderData.range_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.range_ge

/-- info: 'SkewRibbonPeriod.coincidentReader_of_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincidentReader_of_sync

/-- info: 'SkewRibbonPeriod.one_coincident_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.one_coincident_exit

/-- info: 'SkewRibbonPeriod.one_coincident_exit_of_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.one_coincident_exit_of_sync

/-- info: 'SkewRibbonPeriod.cellSchur_eq_corner_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cellSchur_eq_corner_skew

/-- info: 'SkewRibbonPeriod.hat_pow_dvd_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hat_pow_dvd_corner

/-- info: 'SkewRibbonPeriod.exists_corner_component_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_corner_component_span

/-- info: 'SkewRibbonPeriod.not_lowCorner_of_hat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_lowCorner_of_hat

/-- info: 'SkewRibbonPeriod.phase_lt_of_lowCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.phase_lt_of_lowCorner

/-- info: 'SkewRibbonPeriod.derivation_isWeightedHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_isWeightedHomogeneous

/-- info: 'SkewRibbonPeriod.component_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.component_derivation

/-- info: 'SkewRibbonPeriod.clockDer_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_isHomogeneous

/-- info: 'SkewRibbonPeriod.hallDer_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_isHomogeneous

/-- info: 'SkewRibbonPeriod.clockDer_component_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_component_eq_zero

/-- info: 'SkewRibbonPeriod.hallDer_component_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_component_eq_zero

/-- info: 'SkewRibbonPeriod.height_step_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_step_word

/-- info: 'SkewRibbonPeriod.word_01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.word_01

/-- info: 'SkewRibbonPeriod.card_flag_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_flag_window

/-- info: 'SkewRibbonPeriod.card_flag_window_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_flag_window_singleton

/-- info: 'SkewRibbonPeriod.isSingletonAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSingletonAt_zero

/-- info: 'SkewRibbonPeriod.isSingletonAt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isSingletonAt_last

/-- info: 'SkewRibbonPeriod.ReaderData.span_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.span_div

/-- info: 'SkewRibbonPeriod.ReaderData.private_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.private_count_eq

/-- info: 'SkewRibbonPeriod.ReaderData.marked_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ReaderData.marked_count_eq

/-- info: 'SkewRibbonPeriod.stairBlock_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairBlock_mul

/-- info: 'SkewRibbonPeriod.stairMat_mul_stairInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairMat_mul_stairInv

/-- info: 'SkewRibbonPeriod.stairInv_mul_stairMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairInv_mul_stairMat

/-- info: 'SkewRibbonPeriod.stairMat_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairMat_inv

/-- info: 'SkewRibbonPeriod.stairInvBlock_row_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairInvBlock_row_rankOne

/-- info: 'SkewRibbonPeriod.det_stairMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_stairMat

/-- info: 'SkewRibbonPeriod.rankOne_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rankOne_mul_apply

/-- info: 'SkewRibbonPeriod.stairInvBlock_last_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairInvBlock_last_zero

/-- info: 'SkewRibbonPeriod.stairEnds_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stairEnds_apply

/-- info: 'SkewRibbonPeriod.det_stairBorder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_stairBorder

/-- info: 'SkewRibbonPeriod.clockDer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_complete

/-- info: 'SkewRibbonPeriod.hallDer_complete_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_complete_sub

/-- info: 'SkewRibbonPeriod.derivation_topMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.derivation_topMat

/-- info: 'SkewRibbonPeriod.clockDer_topMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockDer_topMat

/-- info: 'SkewRibbonPeriod.hallDer_topMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hallDer_topMat

/-- info: 'SkewRibbonPeriod.cof_eq_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cof_eq_adjugate

/-- info: 'SkewRibbonPeriod.cof_eq_det_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cof_eq_det_mul_inv

/-- info: 'SkewRibbonPeriod.sum_cof_eq_det_mul_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_cof_eq_det_mul_trace
