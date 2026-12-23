/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.BoundaryApp.BranchGeometry
import SkewRibbonRecognition.Children.PreprocessingWitnesses
import SkewRibbonRecognition.Children.MixedProtectedReturns
import SkewRibbonRecognition.Children.EndpointSpliceCurrent
import SkewRibbonRecognition.Boundary.TwoWindowWitnesses
import SkewRibbonRecognition.Children.FiniteResponseClosures
import SkewRibbonRecognition.Cofaces.TransposeCofaceFlags
import SkewRibbonRecognition.Endpoints.MixedUpperStrictSign
import SkewRibbonRecognition.Children.OrdinarySecondDenominator
import SkewRibbonRecognition.Children.MixedTwoCopyPhysical
import SkewRibbonRecognition.Children.PreprocessingAtLanding
import SkewRibbonRecognition.Children.MixedStationaryPacket
import SkewRibbonRecognition.Children.ZeroResponseClosures
import SkewRibbonRecognition.Children.MixedMatrixPowerClosure
import SkewRibbonRecognition.Children.MixedNativeCurrent
import SkewRibbonRecognition.Cofaces.MarkedCofaceProducts
import SkewRibbonRecognition.Children.MixedNativeHeads
import SkewRibbonRecognition.BoundaryApp.TerminalSignedCurrent
import SkewRibbonRecognition.Children.MixedNativeGatesCurrent
import SkewRibbonRecognition.Children.MixedTwoCopyCurrent
import SkewRibbonRecognition.Children.MixedZeroResiduesCurrent
import SkewRibbonRecognition.Comparison.RowTerminal
import SkewRibbonRecognition.BoundaryApp.BranchGeometryTransport
import SkewRibbonRecognition.Children.OrdinaryZeroTransport
import SkewRibbonRecognition.Children.MixedFirstProductsOwnFields
import SkewRibbonRecognition.Children.MixedShortRootCurrent
import SkewRibbonRecognition.Children.MixedTwoCopyOwnFields
import SkewRibbonRecognition.Children.PairedFinite
import SkewRibbonRecognition.Endpoints.UpperWindow
import SkewRibbonRecognition.Children.MixedUpperSignCurrent
import SkewRibbonRecognition.Children.OrdinaryPrivateCurrent
import SkewRibbonRecognition.Children.OrdinaryTwoCopyPhysical
import SkewRibbonRecognition.Cofaces.OrdinaryCofaceProductPairs
import SkewRibbonRecognition.Children.OrdinaryAmplifiedComplete
import SkewRibbonRecognition.Comparison.OrdinaryBorderCompiler
import SkewRibbonRecognition.Children.OrdinaryBorder

/-- info: 'SkewRibbonRecognition.aligned_improvement_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.aligned_improvement_witnesses

/-- info: 'SkewRibbonRecognition.endpoint_splice_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpoint_splice_aligned

/-- info: 'SkewRibbonRecognition.terminal_signed_marked_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.terminal_signed_marked_off

/-- info: 'SkewRibbonRecognition.ordinary_amplified_marked_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_amplified_marked_actual

/-- info: 'SkewRibbonRecognition.empty_amplified_actual_with_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.empty_amplified_actual_with_area

/-- info: 'SkewRibbonRecognition.self_inner_literal_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.self_inner_literal_fiber

/-- info: 'SkewRibbonRecognition.self_inner_positive_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.self_inner_positive_fold

/-- info: 'SkewRibbonRecognition.preprocessing_actual_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.preprocessing_actual_upper

/-- info: 'SkewRibbonRecognition.Comparison.mixed_protected_first_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.mixed_protected_first_returns

/-- info: 'SkewRibbonRecognition.endpointSplice_statement_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointSplice_statement_of_current

/-- info: 'SkewRibbonRecognition.two_window_ordinary_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.two_window_ordinary_cells

/-- info: 'SkewRibbonRecognition.two_window_mixed_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.two_window_mixed_cells

/-- info: 'SkewRibbonRecognition.preprocessing_on_common_finer_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.preprocessing_on_common_finer_actual

/-- info: 'SkewRibbonRecognition.ordinary_response_closure_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_response_closure_of_current

/-- info: 'SkewRibbonRecognition.mixed_finite_responses_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_finite_responses_of_current

/-- info: 'SkewRibbonRecognition.transpose_child_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.transpose_child_explicit

/-- info: 'SkewRibbonRecognition.transpose_pair_sign_signed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.transpose_pair_sign_signed

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_upper_strict_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Endpoints.mixed_upper_strict_d

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_upper_strict_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Endpoints.mixed_upper_strict_c

/-- info: 'SkewRibbonRecognition.second_response_denominator_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.second_response_denominator_branch

/-- info: 'SkewRibbonRecognition.mixed_twoCopy_physical_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_twoCopy_physical_off

/-- info: 'SkewRibbonRecognition.mixed_active_stationary_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_active_stationary_packet

/-- info: 'SkewRibbonRecognition.ordinary_zero_closures_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_zero_closures_of_current

/-- info: 'SkewRibbonRecognition.empty_zero_closures_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.empty_zero_closures_of_current

/-- info: 'SkewRibbonRecognition.mixed_zero_signature_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_zero_signature_of_current

/-- info: 'SkewRibbonRecognition.mixed_matrix_powers_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_matrix_powers_of_current

/-- info: 'SkewRibbonRecognition.mixed_native_rows_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_native_rows_of_current

/-- info: 'SkewRibbonRecognition.mixed_heads_of_CF0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_heads_of_CF0

/-- info: 'SkewRibbonRecognition.cofaceP_marked_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.cofaceP_marked_products

/-- info: 'SkewRibbonRecognition.cofaceG_marked_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.cofaceG_marked_products

/-- info: 'SkewRibbonRecognition.mixed_intercept_exclusion_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_intercept_exclusion_of_current

/-- info: 'SkewRibbonRecognition.mixed_native_negative_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_native_negative_of_current

/-- info: 'SkewRibbonRecognition.mixed_native_positive_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_native_positive_of_current

/-- info: 'SkewRibbonRecognition.mixed_CF0_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_CF0_of_current

/-- info: 'SkewRibbonRecognition.mixed_upper_terminal_false_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_upper_terminal_false_of_current

/-- info: 'SkewRibbonRecognition.terminal_signed_marked_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.terminal_signed_marked_of_current

/-- info: 'SkewRibbonRecognition.mixed_twoCopy_physical_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_twoCopy_physical_of_current

/-- info: 'SkewRibbonRecognition.mixed_zero_residues_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_zero_residues_of_current

/-- info: 'SkewRibbonRecognition.Comparison.fine_row_top_of_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.fine_row_top_of_baseline

/-- info: 'SkewRibbonRecognition.ordinary_pair_marked_of_physical_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_pair_marked_of_physical_b

/-- info: 'SkewRibbonRecognition.terminal_signed_physical_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.terminal_signed_physical_case_b

/-- info: 'SkewRibbonRecognition.ordinary_amplified_physical_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_amplified_physical_case_b

/-- info: 'SkewRibbonRecognition.ordinary_zero_closures_case_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_zero_closures_case_b

/-- info: 'SkewRibbonRecognition.ordinary_b_pairs_div_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_b_pairs_div_clock

/-- info: 'SkewRibbonRecognition.mixed_short_root_of_zero_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_short_root_of_zero_current

/-- info: 'SkewRibbonRecognition.mixed_twoCopy_children_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_twoCopy_children_of_zero

/-- info: 'SkewRibbonRecognition.mixed_twoCopy_both_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_twoCopy_both_fields

/-- info: 'SkewRibbonRecognition.mixed_active_child_products_both_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_active_child_products_both_fields

/-- info: 'SkewRibbonRecognition.ordinary_finite_both_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_finite_both_fields

/-- info: 'SkewRibbonRecognition.mixed_finite_both_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_finite_both_fields

/-- info: 'SkewRibbonRecognition.Endpoints.mixed_upper_actual_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Endpoints.mixed_upper_actual_windows

/-- info: 'SkewRibbonRecognition.mixed_upper_sign_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mixed_upper_sign_of_current

/-- info: 'SkewRibbonRecognition.landingRowValue_of_current_pinched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.landingRowValue_of_current_pinched

/-- info: 'SkewRibbonRecognition.ordinary_negative_active_private_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_negative_active_private_of_current

/-- info: 'SkewRibbonRecognition.ordinary_twoCopy_physical_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_twoCopy_physical_a

/-- info: 'SkewRibbonRecognition.ordinary_G_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_G_products

/-- info: 'SkewRibbonRecognition.ordinary_P_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_P_products

/-- info: 'SkewRibbonRecognition.coface_G_lists_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coface_G_lists_placed

/-- info: 'SkewRibbonRecognition.coface_P_lists_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.coface_P_lists_placed

/-- info: 'SkewRibbonRecognition.ordinary_marked_complete_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_marked_complete_original

/-- info: 'SkewRibbonRecognition.ordinary_complete_amplified_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_complete_amplified_a

/-- info: 'SkewRibbonRecognition.Comparison.ordinary_border_compiler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.ordinary_border_compiler

/-- info: 'SkewRibbonRecognition.ordinary_border_neutral_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_border_neutral_values

/-- info: 'SkewRibbonRecognition.ordinary_P_borders_of_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.ordinary_P_borders_of_current
