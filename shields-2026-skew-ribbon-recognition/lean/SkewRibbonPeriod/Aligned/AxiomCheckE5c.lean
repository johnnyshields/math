-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/AxiomCheckE5c.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.FullImageMixed
import SkewRibbonPeriod.Aligned.FullImageMixed2
import SkewRibbonPeriod.Aligned.TriangularTop
import SkewRibbonPeriod.Aligned.InitialForm
import SkewRibbonPeriod.Aligned.CoreBridge
import SkewRibbonPeriod.Aligned.DistinctLeading

/-!
# Axiom footprint guards for the mixed-mark full-image ratios
-/

/-- info: 'SkewRibbonPeriod.ordinary_source_mixed_fine_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordinary_source_mixed_fine_false

/-- info: 'SkewRibbonPeriod.mixed_source_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_ratio

/-- info: 'SkewRibbonPeriod.mixed_source_ratio_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_ratio_mixed

/-- info: 'SkewRibbonPeriod.mixed_source_ratio_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_ratio_ordinary

/-- info: 'SkewRibbonPeriod.wWord_replicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wWord_replicate

/-- info: 'SkewRibbonPeriod.not_dvd_of_supported_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_of_supported_below

/-- info: 'SkewRibbonPeriod.mixedChi_mem_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixedChi_mem_supported

/-- info: 'SkewRibbonPeriod.not_dvd_mixedChi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.not_dvd_mixedChi

/-- info: 'SkewRibbonPeriod.mixed_terminal_image_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_terminal_image_ne_zero

/-- info: 'SkewRibbonPeriod.mixed_reduced_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_reduced_identity

/-- info: 'SkewRibbonPeriod.mixed_cofactor_top_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_cofactor_top_degree

/-- info: 'SkewRibbonPeriod.mixed_source_dvd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_dvd_image

/-- info: 'SkewRibbonPeriod.mixed_source_ratio_rotated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_ratio_rotated

/-- info: 'SkewRibbonPeriod.mixed_source_ratio_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_source_ratio_readout

/-- info: 'SkewRibbonPeriod.degreeOf_aeval_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_aeval_le

/-- info: 'SkewRibbonPeriod.degreeOf_aeval_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_aeval_top_le

/-- info: 'SkewRibbonPeriod.degreeOf_aeval_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_aeval_above

/-- info: 'SkewRibbonPeriod.leadPart_add_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadPart_add_lowPart

/-- info: 'SkewRibbonPeriod.leadPart_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadPart_ne_zero

/-- info: 'SkewRibbonPeriod.degreeOf_aeval_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.degreeOf_aeval_top

/-- info: 'SkewRibbonPeriod.boardMat_eq_unit_add_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardMat_eq_unit_add_off

/-- info: 'SkewRibbonPeriod.boardDet_eq_sum_termH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_eq_sum_termH

/-- info: 'SkewRibbonPeriod.termH_isHomogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.termH_isHomogeneous

/-- info: 'SkewRibbonPeriod.termH_unmatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.termH_unmatched

/-- info: 'SkewRibbonPeriod.homogeneousComponent_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.homogeneousComponent_low

/-- info: 'SkewRibbonPeriod.termH_unitRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.termH_unitRows

/-- info: 'SkewRibbonPeriod.homogeneousComponent_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.homogeneousComponent_core

/-- info: 'SkewRibbonPeriod.ordLow_eq_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordLow_eq_of_components

/-- info: 'SkewRibbonPeriod.ordLow_inOrd_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordLow_inOrd_core

/-- info: 'SkewRibbonPeriod.core_zeta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_zeta_iff

/-- info: 'SkewRibbonPeriod.core_xi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_xi_iff

/-- info: 'SkewRibbonPeriod.strictAnti_eq_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.strictAnti_eq_of_range

/-- info: 'SkewRibbonPeriod.det_complete_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_complete_congr

/-- info: 'SkewRibbonPeriod.core_schur_eq_retDetH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_schur_eq_retDetH

/-- info: 'SkewRibbonPeriod.inOrd_cellSchur_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inOrd_cellSchur_core


/-- info: 'SkewRibbonPeriod.carriedInvolution_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.carriedInvolution_injective

/-- info: 'SkewRibbonPeriod.coreMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coreMap_injective
