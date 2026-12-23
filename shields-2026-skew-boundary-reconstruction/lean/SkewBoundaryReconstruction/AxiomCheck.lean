/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewBoundaryReconstruction.NoBackflowMargin
import SkewBoundaryReconstruction.MonomialPrefix
import SkewBoundaryReconstruction.ValuedMonge
import SkewBoundaryReconstruction.PassiveTail
import SkewBoundaryReconstruction.CaterpillarMinors
import SkewBoundaryReconstruction.ElbowWitness
import SkewBoundaryReconstruction.TwoCapExclusion
import SkewBoundaryReconstruction.ShiftedFloor
import SkewBoundaryReconstruction.MongeInitialCoefficients
import SkewBoundaryReconstruction.LocusFamily
import SkewBoundaryReconstruction.MajorizationWitnesses
import SkewBoundaryReconstruction.AbstractFamilyWitness
import SkewBoundaryReconstruction.FactorwiseCensus
import SkewBoundaryReconstruction.ScopeWitnesses
import SkewBoundaryReconstruction.StaircasePairCount
import SkewBoundaryReconstruction.StaircaseBoundary
import SkewBoundaryReconstruction.RadixSeparation
import SkewBoundaryReconstruction.StaircaseBoundaryWitness

/-!
# Headline axiom footprints

These guards pin the observed kernel footprints of the manuscript results.
The module imports their minimal producer cover directly to avoid a reexport cycle.
-/

/-- info: 'SkewBoundaryReconstruction.Diagram.boundary_reconstruction_deletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.boundary_reconstruction_deletion

/-- info: 'SkewBoundaryReconstruction.Diagram.boundary_reconstruction_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.boundary_reconstruction_extension

/-- info: 'SkewBoundaryReconstruction.Diagram.two_positive_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.two_positive_extensions

/-- info: 'SkewBoundaryReconstruction.monge_minor_initialForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.monge_minor_initialForm

/-- info: 'SkewBoundaryReconstruction.Diagram.cofactor_initialForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cofactor_initialForm

/-- info: 'SkewBoundaryReconstruction.Diagram.parentAction_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.parentAction_recurrence

/-- info: 'SkewBoundaryReconstruction.Diagram.parentAction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.parentAction_zero

/-- info: 'SkewBoundaryReconstruction.Diagram.rowLength_cofactor_scalar_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.rowLength_cofactor_scalar_recovery

/-- info: 'SkewBoundaryReconstruction.Diagram.parentAction_synchronized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.parentAction_synchronized

/-- info: 'SkewBoundaryReconstruction.Diagram.first_split_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.first_split_anchor

/-- info: 'SkewBoundaryReconstruction.Diagram.defect_no_backflow_square_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.defect_no_backflow_square_margin

/-- info: 'SkewBoundaryReconstruction.Diagram.cap_fixed_minimizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cap_fixed_minimizers

/-- info: 'SkewBoundaryReconstruction.Diagram.equal_pair_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.equal_pair_rigidity

/-- info: 'SkewBoundaryReconstruction.Diagram.cap_fixed_monomial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cap_fixed_monomial_prefix

/-- info: 'SkewBoundaryReconstruction.terminal_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.terminal_gap

/-- info: 'SkewBoundaryReconstruction.Diagram.gridDefect_terminal_of_top_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.gridDefect_terminal_of_top_lt

/-- info: 'SkewBoundaryReconstruction.Diagram.ratioIdentity_fixes_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratioIdentity_fixes_cap

/-- info: 'SkewBoundaryReconstruction.Diagram.ratio_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratio_rigidity

/-- info: 'SkewBoundaryReconstruction.Diagram.ratio_square_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratio_square_gap

/-- info: 'SkewBoundaryReconstruction.Diagram.ratio_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratio_floor

/-- info: 'SkewBoundaryReconstruction.caterpillar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.caterpillar

/-- info: 'SkewBoundaryReconstruction.Diagram.cap_fixed_boundary_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cap_fixed_boundary_response

/-- info: 'SkewBoundaryReconstruction.Diagram.cap_fixed_ratio_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cap_fixed_ratio_response

/-- info: 'SkewBoundaryReconstruction.elbowVector_ratioIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.elbowVector_ratioIdentity

/-- info: 'SkewBoundaryReconstruction.elbowWitness_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.elbowWitness_actions

/-- info: 'SkewBoundaryReconstruction.Diagram.first_split_majorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.first_split_majorization

/-- info: 'SkewBoundaryReconstruction.Diagram.cap_fixed_comparability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cap_fixed_comparability

/-- info: 'SkewBoundaryReconstruction.ValuedMongeFamily.abstract_monge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.ValuedMongeFamily.abstract_monge

/-- info: 'SkewBoundaryReconstruction.Diagram.passive_tail_both_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.passive_tail_both_passive

/-- info: 'SkewBoundaryReconstruction.Diagram.passive_tail_block_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.passive_tail_block_factorization

/-- info: 'SkewBoundaryReconstruction.Diagram.two_cap_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.two_cap_exclusion

/-- info: 'SkewBoundaryReconstruction.Diagram.ratio_floor_supplies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratio_floor_supplies

/-- info: 'SkewBoundaryReconstruction.Diagram.double_cap_kills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.double_cap_kills

/-- info: 'SkewBoundaryReconstruction.Diagram.unique_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.unique_ratio

/-- info: 'SkewBoundaryReconstruction.TwoSeries.wordMatrix_det_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.TwoSeries.wordMatrix_det_reversal

/-- info: 'SkewBoundaryReconstruction.TwoSeries.wordMatrix_det_coefficientMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.TwoSeries.wordMatrix_det_coefficientMinor

/-- info: 'SkewBoundaryReconstruction.factorwise_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.factorwise_schur_eq

/-- info: 'SkewBoundaryReconstruction.Diagram.ratio_shifted_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.ratio_shifted_floor

/-- info: 'SkewBoundaryReconstruction.monge_minor_initial_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.monge_minor_initial_coefficient

/-- info: 'SkewBoundaryReconstruction.Diagram.translationEquivalent_of_cofactorTuple_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.translationEquivalent_of_cofactorTuple_eq

/-- info: 'SkewBoundaryReconstruction.staircase_ratioIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.staircase_ratioIdentity

/-- info: 'SkewBoundaryReconstruction.staircase_schurFunction_ne_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.staircase_schurFunction_ne_reverse

/-- info: 'SkewBoundaryReconstruction.locusFamily_defect_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.locusFamily_defect_support

/-- info: 'SkewBoundaryReconstruction.locusFamily_leading_valuations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.locusFamily_leading_valuations

/-- info: 'SkewBoundaryReconstruction.locusFamily_floor_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.locusFamily_floor_gap

/-- info: 'SkewBoundaryReconstruction.locusFamily_positive_support_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.locusFamily_positive_support_card

/-- info: 'SkewBoundaryReconstruction.Diagram.one_extension_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.one_extension_insufficient

/-- info: 'SkewBoundaryReconstruction.Diagram.equalChain_square_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.equalChain_square_actions

/-- info: 'SkewBoundaryReconstruction.formalTerminalVector_not_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.formalTerminalVector_not_actual

/-- info: 'SkewBoundaryReconstruction.Diagram.higherStratum_weight_forty_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.higherStratum_weight_forty_three

/-- info: 'SkewBoundaryReconstruction.movingCap_actual_peels_incomparable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.movingCap_actual_peels_incomparable

/-- info: 'SkewBoundaryReconstruction.abstractFamily_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.abstractFamily_witness

/-- info: 'SkewBoundaryReconstruction.abstractFamily_no_common_sampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.abstractFamily_no_common_sampling

/-- info: 'SkewBoundaryReconstruction.factorwise_census_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.factorwise_census_minimal

/-- info: 'SkewBoundaryReconstruction.factorwise_census_four_at_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.factorwise_census_four_at_nine

/-- info: 'SkewBoundaryReconstruction.nonpalindromic_reversal_pairs_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.nonpalindromic_reversal_pairs_card

/-- info: 'SkewBoundaryReconstruction.Diagram.cofactor_radixCollapse_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.cofactor_radixCollapse_eq_iff

/-- info: 'SkewBoundaryReconstruction.Diagram.floorMargin_gap_unbounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.floorMargin_gap_unbounded

/-- info: 'SkewBoundaryReconstruction.Diagram.fingerprint_not_equality_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.Diagram.fingerprint_not_equality_certificate

/-- info: 'SkewBoundaryReconstruction.staircase_boundary_three_ratio_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.staircase_boundary_three_ratio_exclusion

/-- info: 'SkewBoundaryReconstruction.endpointThreeWitness_residual_initialForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.endpointThreeWitness_residual_initialForm

/-- info: 'SkewBoundaryReconstruction.cap_shift_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewBoundaryReconstruction.cap_shift_square
