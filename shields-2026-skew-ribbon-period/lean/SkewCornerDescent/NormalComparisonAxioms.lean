-- TODO-COPIED: skew-corner-descent/lean/SkewCornerDescent/NormalComparisonAxioms.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/


import SkewCornerDescent.LiteralRecoveryAxioms

/-!
# Complete original normal-comparison axiom guards

Guards the complete original coefficient, literal-root, intrinsic-order,
response-valuation and finite ordinary-gauge constructions.
-/

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_vertical_core_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_vertical_core_phase

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompletedGap_internal_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompletedGap_internal_endpoints

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompletedGap_last_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompletedGap_last_endpoints

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_copy

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_mod

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_projection

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_period

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_completed_gap_window

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_vertical_period_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_vertical_period_gradient

/-- info: 'SkewCornerDescent.Matrix.originalVerticalClosure_component_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.originalVerticalClosure_component_disjoint

/-- info: 'SkewCornerDescent.finite_repeated_word_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_repeated_word_phase

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_core_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_core_words

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_core_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_core_words

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_core_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_core_word

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_core_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_core_phase

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_gap_period_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_gap_period_data

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_period_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_period_gradient

/-- info: 'SkewCornerDescent.finite_spliced_word_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_spliced_word_phase

/-- info: 'SkewCornerDescent.Matrix.signed_disjoint_pair_log_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.signed_disjoint_pair_log_cancellation

/-- info: 'SkewCornerDescent.Matrix.adjacent_pair_interval_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.adjacent_pair_interval_product

/-- info: 'SkewCornerDescent.Matrix.normal_marked_period_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normal_marked_period_jets

/-- info: 'SkewCornerDescent.Matrix.normal_marked_log_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normal_marked_log_overlap

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_partition_coeff_one_intervals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_partition_coeff_one_intervals

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_marked_log_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_marked_log_overlap

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_open_overlap_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_open_overlap_comparison

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_ordered_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVerticalClosure_ordered_response

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalEndpointProfiles_literal_window_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalEndpointProfiles_literal_window_translate

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_lower_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_lower_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_lower_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_lower_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_matrix_window_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_matrix_window_cancellation

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_endpoint_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_upper_endpoint_polynomials

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_endpoint_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalWindow_lower_endpoint_polynomials

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_endpoint_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_endpoint_polynomials

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_endpoint_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_endpoint_polynomials

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_prefix_long_self_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_prefix_long_self_gradient

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_prefix_self_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_prefix_self_gradient

/-- info: 'SkewCornerDescent.Matrix.contiguousMatrixWindow_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.contiguousMatrixWindow_copy

/-- info: 'SkewCornerDescent.Matrix.contiguousMatrixWindow_sum_copy_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.contiguousMatrixWindow_sum_copy_tail

/-- info: 'SkewCornerDescent.Matrix.fixed_offset_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.fixed_offset_pair_sum

/-- info: 'SkewCornerDescent.Matrix.positive_difference_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.positive_difference_pair_sum

/-- info: 'SkewCornerDescent.Matrix.ordered_difference_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.ordered_difference_pair_sum

/-- info: 'SkewCornerDescent.Matrix.fixed_interval_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.fixed_interval_product

/-- info: 'SkewCornerDescent.Matrix.fixed_interval_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.fixed_interval_sum

/-- info: 'SkewCornerDescent.Matrix.interval_overlap_start_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.interval_overlap_start_sum

/-- info: 'SkewCornerDescent.Matrix.matrix_interval_charge_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.matrix_interval_charge_windows

/-- info: 'SkewCornerDescent.Matrix.matrix_vertex_charge_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.matrix_vertex_charge_windows

/-- info: 'SkewCornerDescent.Matrix.finite_intervals_overlap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.finite_intervals_overlap_iff

/-- info: 'SkewCornerDescent.Matrix.overlapping_interval_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.overlapping_interval_pair_sum

/-- info: 'SkewCornerDescent.Matrix.matrix_overlap_charge_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.matrix_overlap_charge_windows

/-- info: 'SkewCornerDescent.Matrix.normalOpenOverlapCharge_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalOpenOverlapCharge_windows

/-- info: 'SkewCornerDescent.Matrix.contiguousMatrixWindow_sum_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.contiguousMatrixWindow_sum_starts

/-- info: 'SkewCornerDescent.Matrix.normalOpenOverlapCharge_copy_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalOpenOverlapCharge_copy_tail

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_normal_open_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_normal_open_prefixes

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_open_prefix_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_open_prefix_comparison

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_first_log_intervals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_first_log_intervals

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_first_log_windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_first_log_windows

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_first_log_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalComparison_first_log_prefixes

/-- info: 'SkewCornerDescent.Matrix.one_active_comparison_first_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.one_active_comparison_first_log

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalRetainedComparison_first_defect_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalRetainedComparison_first_defect_prefixes

/-- info: 'SkewCornerDescent.Matrix.normalized_log_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalized_log_constant_mul

/-- info: 'SkewCornerDescent.Matrix.normalized_log_pow_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalized_log_pow_complete

/-- info: 'SkewCornerDescent.Matrix.normalized_log_balanced_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalized_log_balanced_powers

/-- info: 'SkewCornerDescent.Matrix.originalVerticalClosure_corner_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.originalVerticalClosure_corner_inventory

/-- info: 'SkewCornerDescent.Matrix.originalOrdinaryClosure_complementary_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.originalOrdinaryClosure_complementary_square

/-- info: 'SkewCornerDescent.Matrix.originalAmalgamation_corner_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.originalAmalgamation_corner_power

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_removed_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_removed_factorization

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_removed_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_removed_units

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_log_removed_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_log_removed_split

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_log_comparison_of_removed_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_normal_log_comparison_of_removed_balance

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinaryClosure_removed_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinaryClosure_removed_square

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinary_removed_power_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinary_removed_power_balance

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinary_normal_log_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinary_normal_log_comparison

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinaryComparison_first_defect_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalOrdinaryComparison_first_defect_prefixes

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_schur_open_prefix_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_schur_open_prefix_comparison

/-- info: 'SkewCornerDescent.Matrix.copied_matrix_word_periods' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.copied_matrix_word_periods

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_upper_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_upper_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_upper_internal_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_upper_internal_matrix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_internal_word_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_internal_word_periods

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_internal_word_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_internal_word_periods

/-- info: 'SkewCornerDescent.Matrix.normalized_log_inv_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalized_log_inv_complete

/-- info: 'SkewCornerDescent.Matrix.residue_matched_ratio_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.residue_matched_ratio_log

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_comparison_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_comparison_prefixes

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_profile_word_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_profile_word_period

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_word_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_word_period

/-- info: 'SkewCornerDescent.CyclicWindows.cyclic_pair_position_multiplicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.cyclic_pair_position_multiplicity

/-- info: 'SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period

/-- info: 'SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period_multiple

/-- info: 'SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period_multiple_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.windowProduct_of_zmod_period_multiple_succ

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_self_profile_coeff_eq_of_residue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_self_profile_coeff_eq_of_residue_eq

/-- info: 'SkewCornerDescent.near_one_prod_coeff_before_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.near_one_prod_coeff_before_twice

/-- info: 'SkewCornerDescent.directed_profile_ratio_sum_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.directed_profile_ratio_sum_low

/-- info: 'SkewCornerDescent.directed_cross_profile_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.directed_cross_profile_energy

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_cross_profile_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_cross_profile_energy

/-- info: 'SkewCornerDescent.Matrix.normalDiagonalCycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalDiagonalCycle_eq

/-- info: 'SkewCornerDescent.Matrix.normalAdjacentCycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalAdjacentCycle_eq

/-- info: 'SkewCornerDescent.Matrix.normalFirstPrefixCharge_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalFirstPrefixCharge_cyclic

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_first_log_cyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_first_log_cyclic

/-- info: 'SkewCornerDescent.directed_cross_profile_sum_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.directed_cross_profile_sum_low

/-- info: 'SkewCornerDescent.finite_periodic_window_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_periodic_window_sum

/-- info: 'SkewCornerDescent.finite_periodic_shift_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_periodic_shift_sum

/-- info: 'SkewCornerDescent.finite_periodic_window_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_periodic_window_product

/-- info: 'SkewCornerDescent.finite_periodic_window_product_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_periodic_window_product_succ

/-- info: 'SkewCornerDescent.Matrix.normalOpenPrefixCharge_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalOpenPrefixCharge_factor

/-- info: 'SkewCornerDescent.finite_periodic_word_eq_of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.finite_periodic_word_eq_of_prefix

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_normal_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_normal_constant

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_normal_residue_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_normal_residue_cycle

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_normal_residue_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalAmalgamation_normal_residue_cycle

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_long_charge_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_long_charge_identity

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_raw_chart_laurent_first_jet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_raw_chart_laurent_first_jet

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_self_chart_correction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_self_chart_correction

/-- info: 'SkewCornerDescent.CyclicWindows.windowSum_of_zmod_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.windowSum_of_zmod_period

/-- info: 'SkewCornerDescent.CyclicWindows.windowSum_of_zmod_period_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.windowSum_of_zmod_period_multiple

/-- info: 'SkewCornerDescent.CyclicWindows.balanced_periodic_prefix_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.balanced_periodic_prefix_sums

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalSelfPrefixCharge_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalSelfPrefixCharge_split

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_balanced_self_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_balanced_self_charge

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_long_prefix_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_long_prefix_gradient

/-- info: 'SkewCornerDescent.Matrix.normalLongPrefixCharge_residue_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.normalLongPrefixCharge_residue_factor

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_long_charge_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_long_charge_profiles

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_self_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_amalgamation_self_charge

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_cross_self_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_cross_self_identity

/-- info: 'SkewCornerDescent.CyclicWindows.phaseCycleEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.phaseCycleEquiv_apply

/-- info: 'SkewCornerDescent.CyclicWindows.phaseCycleEquiv_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.phaseCycleEquiv_shift

/-- info: 'SkewCornerDescent.CyclicWindows.phaseCycleEquiv_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.phaseCycleEquiv_periodic

/-- info: 'SkewCornerDescent.CyclicWindows.sum_phaseCycleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.sum_phaseCycleEquiv

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_height_eq_completed_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_height_eq_completed_gap

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_height_gt_twice_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_height_gt_twice_top

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_cycle

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_internal_height_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_internal_height_cycle

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_height_residue_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_profile_height_residue_cycle

/-- info: 'SkewCornerDescent.directed_cross_profile_invariant_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.directed_cross_profile_invariant_sum

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_self_profile_family_jets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_self_profile_family_jets

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_cross_profile_sum_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_cross_profile_sum_low

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profile_energy_jets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profile_energy_jets

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_cross_self_cyclic_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_cross_self_cyclic_charge

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_family_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_family_data

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_energy_jets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_energy_jets

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_laurent_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_phase_laurent_energy

/-- info: 'SkewCornerDescent.CyclicWindows.cyclic_profile_charge_phases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.cyclic_profile_charge_phases

/-- info: 'SkewCornerDescent.CyclicWindows.phaseCycleEquiv_periodic_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.CyclicWindows.phaseCycleEquiv_periodic_map

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_filtered_cross_self_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalClosure_filtered_cross_self_charge

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_phase_energy_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalCompleted_normal_phase_energy_derivative

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_profiles_mem_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalLocalResponse_profiles_mem_lower

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.original_endpoint_profile_coeff_high_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.original_endpoint_profile_coeff_high_zero

/-- info: 'SkewCornerDescent.Matrix.originalVertical_virtual_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.originalVertical_virtual_factor

/-- info: 'SkewCornerDescent.Matrix.residue_matched_negative_factor_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.residue_matched_negative_factor_log

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalVertical_normal_virtual_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalVertical_normal_virtual_factor

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profiles_mem_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profiles_mem_lower

/-- info: 'SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profile_coeff_high_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  SkewCornerDescent.Matrix.SelectedCoordinate.originalInternal_profile_coeff_high_zero
