/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionStarRecords
import SkewRibbonRecognition.Completion.SourceReductionStarMark

/-!
# Axiom footprint of the principal-star source reduction

The Wronskian of the local mark and the bridge to the composed source at an ordinary or empty
finer.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.derivation_det_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.derivation_det_single

/-- info: 'SkewRibbonRecognition.bordered_wronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.bordered_wronskian

/-- info: 'SkewRibbonRecognition.markMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markMat_apply

/-- info: 'SkewRibbonRecognition.markMat_map_dh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markMat_map_dh

/-- info: 'SkewRibbonRecognition.markSign_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markSign_sq

/-- info: 'SkewRibbonRecognition.det_markMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.det_markMat

/-- info: 'SkewRibbonRecognition.dh_markSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dh_markSign

/-- info: 'SkewRibbonRecognition.markLW_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markLW_selected

/-- info: 'SkewRibbonRecognition.markLW_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markLW_native

/-- info: 'SkewRibbonRecognition.markRW_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markRW_selected

/-- info: 'SkewRibbonRecognition.markRW_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.markRW_native

/-- info: 'SkewRibbonRecognition.mark_wronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mark_wronskian

/-- info: 'SkewRibbonRecognition.not_dvd_wronskian' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.not_dvd_wronskian

/-- info: 'SkewRibbonRecognition.ordinary_mark_wronskian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_mark_wronskian

/-- info: 'SkewRibbonRecognition.caseA_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_phases

/-- info: 'SkewRibbonRecognition.caseA_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_slots

/-- info: 'SkewRibbonRecognition.caseA_Xv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_Xv

/-- info: 'SkewRibbonRecognition.caseA_betaX_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_betaX_eq

/-- info: 'SkewRibbonRecognition.caseA_betaY_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_betaY_eq

/-- info: 'SkewRibbonRecognition.caseANativeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseANativeData

/-- info: 'SkewRibbonRecognition.caseA_B_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_B_ne_zero

/-- info: 'SkewRibbonRecognition.caseA_C_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_C_ne_zero

/-- info: 'SkewRibbonRecognition.caseA_A_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.caseA_A_ne_zero

/-- info: 'SkewRibbonRecognition.cCM_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cCM_card

/-- info: 'SkewRibbonRecognition.cRows_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cRows_image

/-- info: 'SkewRibbonRecognition.cCols_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cCols_image

/-- info: 'SkewRibbonRecognition.cRows_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cRows_injective

/-- info: 'SkewRibbonRecognition.cCols_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cCols_injective

/-- info: 'SkewRibbonRecognition.cBordered_eq_ofLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cBordered_eq_ofLabels

/-- info: 'SkewRibbonRecognition.cBordered_adjugate_eq_diagramAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cBordered_adjugate_eq_diagramAdj

/-- info: 'SkewRibbonRecognition.cHyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cHyps

/-- info: 'SkewRibbonRecognition.cHA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cHA

/-- info: 'SkewRibbonRecognition.cHB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cHB

/-- info: 'SkewRibbonRecognition.cHC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cHC

/-- info: 'SkewRibbonRecognition.leftRecord_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftRecord_c

/-- info: 'SkewRibbonRecognition.leftRecord_c_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftRecord_c_selected

/-- info: 'SkewRibbonRecognition.rightRecord_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rightRecord_c

/-- info: 'SkewRibbonRecognition.rightRecord_c_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rightRecord_c_selected

/-- info: 'SkewRibbonRecognition.cexists_flag_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cexists_flag_left

/-- info: 'SkewRibbonRecognition.cexists_flag_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cexists_flag_right

/-- info: 'SkewRibbonRecognition.cK0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.cK0_ne_zero

/-- info: 'SkewRibbonRecognition.derivation_derivation_det_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.derivation_derivation_det_single

/-- info: 'SkewRibbonRecognition.derivation_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.derivation_det_zero

/-- info: 'SkewRibbonRecognition.wronskian_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wronskian_constant

/-- info: 'SkewRibbonRecognition.mark_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mark_affine
