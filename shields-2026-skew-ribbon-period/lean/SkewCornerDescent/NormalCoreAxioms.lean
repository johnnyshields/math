-- TODO-COPIED: skew-corner-descent/lean/SkewCornerDescent/NormalCoreAxioms.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/

import SkewCornerDescent.Matrix.OriginalNormalSelectedCores

/-!
# Complete original all-normal-order core-profile axiom guards

Guards the genuine normal inverses, complete endpoint-strip locality,
and both literal source-selected proper-core bridges used by `lem:early-recovery`.
-/

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.normalPolynomialSeries_of_top_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.normalPolynomialSeries_of_top_notMem

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.normal_hh_of_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.normal_hh_of_lt_top

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_matrix_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_matrix_constant

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_incoming_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_incoming_constant

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_outgoing_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_outgoing_constant

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_inverse_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_inverse_constant

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_incoming

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_outgoing

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_left_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_left_polynomial

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_right_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.selected_core_normal_right_polynomial

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalNormalRemovedInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalNormalRemovedInverse

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalResponseNormalIntervalInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalResponseNormalIntervalInverse

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_profile_low_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_profile_low_strip

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_profile_low_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_profile_low_strip

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_strip_eq_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_strip_eq_core

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_strip_eq_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_strip_eq_core

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_profile_low_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_left_profile_low_core

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_profile_low_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_right_profile_low_core

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_profile_product_low_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_profile_product_low_cores

