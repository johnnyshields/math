/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# Axiom footprint of the bridge to the composed source `E`

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.mem_chainUnion_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.mem_chainUnion_native

/-- info: 'SkewRibbonRecognition.ordinary_betaX_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_betaX_eq

/-- info: 'SkewRibbonRecognition.ordinary_betaY_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_betaY_eq

/-- info: 'SkewRibbonRecognition.hwd_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.hwd_eq_card

/-- info: 'SkewRibbonRecognition.ordinaryNativeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinaryNativeData

/-- info: 'SkewRibbonRecognition.adjugate_submatrix_equivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.adjugate_submatrix_equivs

/-- info: 'SkewRibbonRecognition.sortEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.sortEquiv

/-- info: 'SkewRibbonRecognition.orderEmb_sortEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.orderEmb_sortEquiv

/-- info: 'SkewRibbonRecognition.ofLabels_eq_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ofLabels_eq_submatrix

/-- info: 'SkewRibbonRecognition.keyedAdj_xi_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.keyedAdj_xi_zeta

/-- info: 'SkewRibbonRecognition.adjugate_ofLabels_eq_keyedAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.adjugate_ofLabels_eq_keyedAdj

/-- info: 'SkewRibbonRecognition.jtDet_ne_zero_of_interlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jtDet_ne_zero_of_interlaced

/-- info: 'SkewRibbonRecognition.tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.tail_le

/-- info: 'SkewRibbonRecognition.ordinary_B_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_B_ne_zero

/-- info: 'SkewRibbonRecognition.ordinary_C_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_C_ne_zero

/-- info: 'SkewRibbonRecognition.ordinary_A_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordinary_A_ne_zero

/-- info: 'SkewRibbonRecognition.portXs_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.portXs_injective

/-- info: 'SkewRibbonRecognition.portYs_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.portYs_injective

/-- info: 'SkewRibbonRecognition.exists_portYs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_portYs_zero

/-- info: 'SkewRibbonRecognition.exists_portXs_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_portXs_span

/-- info: 'SkewRibbonRecognition.eRows_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eRows_image

/-- info: 'SkewRibbonRecognition.eCols_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eCols_image

/-- info: 'SkewRibbonRecognition.eRows_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eRows_injective

/-- info: 'SkewRibbonRecognition.eCols_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eCols_injective

/-- info: 'SkewRibbonRecognition.eBordered_eq_ofLabels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eBordered_eq_ofLabels

/-- info: 'SkewRibbonRecognition.bordered_adjugate_eq_diagramAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.bordered_adjugate_eq_diagramAdj

/-- info: 'SkewRibbonRecognition.leftRecord_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftRecord_E

/-- info: 'SkewRibbonRecognition.leftRecord_E_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.leftRecord_E_selected

/-- info: 'SkewRibbonRecognition.rightRecord_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rightRecord_E

/-- info: 'SkewRibbonRecognition.rightRecord_E_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rightRecord_E_selected

/-- info: 'SkewRibbonRecognition.exists_flag_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_flag_left

/-- info: 'SkewRibbonRecognition.exists_flag_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.exists_flag_right

/-- info: 'SkewRibbonRecognition.eK0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eK0_ne_zero
