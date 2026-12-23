/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.ClippedOperator
import SkewCoframeRigidity.RowDegree
import SkewCoframeRigidity.RowDegreeCoherent
import SkewCoframeRigidity.RowDegreeFractionField
import SkewCoframeRigidity.SpliceExample
import SkewCoframeRigidity.Coframe.CoequalData
import SkewCoframeRigidity.CapRecognition
import SkewCoframeRigidity.FixedCap
import SkewCoframeRigidity.RowCap.Modular
import SkewCoframeRigidity.UnitRestoration.Linearized
import SkewCoframeRigidity.UnitRestoration.SpliceNonzeroMain
import SkewCoframeRigidity.UnitRestoration.AdjugateOrderMain
import SkewCoframeRigidity.UnitRestoration.AdjugateSharp
import SkewCoframeRigidity.UnitRestoration.ZeroFree
import SkewCoframeRigidity.Stationary
import SkewCoframeRigidity.Unshifted
import SkewCoframeRigidity.Chronological
import SkewCoframeRigidity.Periods
import SkewCoframeRigidity.Exchange
import SkewCoframeRigidity.LastCut
import SkewCoframeRigidity.OneOneSplice
import SkewCoframeRigidity.Transfer

/-!
# Axiom regression guard

Pins the axiom footprint of each headline result to Lean's three standard axioms.
-/



/-- info: 'SkewCoframeRigidity.clippedOp_X_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.clippedOp_X_mul

/-- info: 'SkewCoframeRigidity.BetaDiagram.rowDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.BetaDiagram.rowDegree

/-- info: 'SkewCoframeRigidity.BetaDiagram.connected_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.BetaDiagram.connected_irreducible

/-- info: 'SkewCoframeRigidity.hooks_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.hooks_schur_eq

/-- info: 'SkewCoframeRigidity.cellSplice_schur_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.cellSplice_schur_ne

/-- info: 'SkewCoframeRigidity.Coframe.atlasCoords_algebraicIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.atlasCoords_algebraicIndependent

/-- info: 'SkewCoframeRigidity.Coframe.coframe_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.coframe_irreducible

/-- info: 'SkewCoframeRigidity.Coframe.eq_of_coframe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.eq_of_coframe_eq

/-- info: 'SkewCoframeRigidity.Coframe.coequal_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.coequal_data

/-- info: 'SkewCoframeRigidity.Coframe.coequal_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.coequal_distinct

/-- info: 'SkewCoframeRigidity.CapRecognition.WeakCap.numerator_irreducible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.CapRecognition.WeakCap.numerator_irreducible

/-- info: 'SkewCoframeRigidity.CapRecognition.WeakCap.ratio_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.CapRecognition.WeakCap.ratio_injective

/-- info: 'SkewCoframeRigidity.FixedCap.fixed_cap_rigidity_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.FixedCap.fixed_cap_rigidity_unconditional

/-- info: 'SkewCoframeRigidity.FixedCap.schurOf_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.FixedCap.schurOf_splice

/-- info: 'SkewCoframeRigidity.Coframe.finite_injectivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.finite_injectivity

/-- info: 'SkewCoframeRigidity.Coframe.finite_injectivity_unitFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.finite_injectivity_unitFree

/-- info: 'SkewCoframeRigidity.UnitRestoration.coequal_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.coequal_core

/-- info: 'SkewCoframeRigidity.UnitRestoration.linearized_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.linearized_cap

/-- info: 'SkewCoframeRigidity.UnitRestoration.splice_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.splice_nonzero

/-- info: 'SkewCoframeRigidity.Coframe.component_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.component_remainder

/-- info: 'SkewCoframeRigidity.Coframe.top_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.top_support

/-- info: 'SkewCoframeRigidity.Coframe.top_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.top_matching

/-- info: 'SkewCoframeRigidity.Coframe.positive_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.positive_power

/-- info: 'SkewCoframeRigidity.Coframe.hooks_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.hooks_defect

/-- info: 'SkewCoframeRigidity.Coframe.stationary_field_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.stationary_field_descent

/-- info: 'SkewCoframeRigidity.Unshifted.unshifted_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Unshifted.unshifted_exclusion

/-- info: 'SkewCoframeRigidity.Coframe.cohSchur_posRowDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchur_posRowDegree

/-- info: 'SkewCoframeRigidity.Coframe.not_theta_dvd_cohSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.not_theta_dvd_cohSchur

/-- info: 'SkewCoframeRigidity.Coframe.cohSchur_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchur_irreducible

/-- info: 'SkewCoframeRigidity.Coframe.cohSchur_isRelPrime_cohCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchur_isRelPrime_cohCorner

/-- info: 'SkewCoframeRigidity.Coframe.cohSchur_eq_of_schur_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchur_eq_of_schur_eq'

/-- info: 'SkewCoframeRigidity.UnitRestoration.adjugate_difference_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.adjugate_difference_order

/-- info: 'SkewCoframeRigidity.UnitRestoration.contraction_order_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.contraction_order_ge

/-- info: 'SkewCoframeRigidity.Coframe.irreducible_map_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.irreducible_map_of_primitive

/-- info: 'SkewCoframeRigidity.Coframe.dvd_of_map_dvd_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.dvd_of_map_dvd_map

/-- info: 'SkewCoframeRigidity.Coframe.cohSchur_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchur_primitive

/-- info: 'SkewCoframeRigidity.Coframe.cohSchurFrac_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchurFrac_irreducible

/-- info: 'SkewCoframeRigidity.Coframe.cohSchurFrac_isRelPrime_cohCornerFrac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Coframe.cohSchurFrac_isRelPrime_cohCornerFrac

/-- info: 'SkewCoframeRigidity.UnitRestoration.adjDifference_unit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.adjDifference_unit_exact

/-- info: 'SkewCoframeRigidity.UnitRestoration.adjDifference_core_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.adjDifference_core_exact

/-- info: 'SkewCoframeRigidity.UnitRestoration.adjDifference_self_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.adjDifference_self_exact

/-- info: 'SkewCoframeRigidity.UnitRestoration.contraction_unit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.contraction_unit_exact

/-- info: 'SkewCoframeRigidity.UnitRestoration.contraction_core_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.UnitRestoration.contraction_core_exact

/-- info: 'SkewCoframeRigidity.RowCap.Flags.prefix_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.prefix_residual

/-- info: 'SkewCoframeRigidity.RowCap.Flags.ratio_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.ratio_injective

/-- info: 'SkewCoframeRigidity.RowCap.Flags.ratio_largest_dependent_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.ratio_largest_dependent_index

/-- info: 'SkewCoframeRigidity.RowCap.Flags.ratio_steps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.ratio_steps_le

/-- info: 'SkewCoframeRigidity.RowCap.Flags.cap_eq_straight_row_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.cap_eq_straight_row_splice

/-- info: 'SkewCoframeRigidity.RowCap.Flags.ratio_sub_polynomial_iff_sameFlags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.ratio_sub_polynomial_iff_sameFlags

/-- info: 'SkewCoframeRigidity.RowCap.Flags.ratio_not_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.ratio_not_polynomial

/-- info: 'SkewCoframeRigidity.RowCap.Flags.dvd_cap_sub_iff_sameFlags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.dvd_cap_sub_iff_sameFlags

/-- info: 'SkewCoframeRigidity.RowCap.Flags.oppositeRatio_not_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.oppositeRatio_not_polynomial

/-- info: 'SkewCoframeRigidity.RowCap.Flags.oppositeRatio_sub_polynomial_iff_sameFlags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.oppositeRatio_sub_polynomial_iff_sameFlags

/-- info: 'SkewCoframeRigidity.RowCap.Flags.dvd_oppositeCap_sub_iff_sameFlags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.dvd_oppositeCap_sub_iff_sameFlags

/-- info: 'SkewCoframeRigidity.RowCap.eq_of_high_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.eq_of_high_representatives

/-- info: 'SkewCoframeRigidity.RowCap.liftMatrix_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.liftMatrix_injective

/-- info: 'SkewCoframeRigidity.RowCap.residueLift_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.residueLift_congr

/-- info: 'SkewCoframeRigidity.RowCap.Flags.cap_unique_high_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.cap_unique_high_representative

/-- info: 'SkewCoframeRigidity.RowCap.Flags.cap_lift_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.cap_lift_existsUnique

/-- info: 'SkewCoframeRigidity.RowCap.Flags.residueLift_eq_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.residueLift_eq_cap

/-- info: 'SkewCoframeRigidity.Transfer.schur_eq_iff_transfer_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.schur_eq_iff_transfer_physical

/-- info: 'SkewCoframeRigidity.Transfer.schur_eq_iff_transfer_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.schur_eq_iff_transfer_coherent

/-- info: 'SkewCoframeRigidity.Transfer.foil_middleDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.foil_middleDet_eq

/-- info: 'SkewCoframeRigidity.Transfer.foil_schur_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.foil_schur_ne

/-- info: 'SkewCoframeRigidity.Transfer.foil_transfer_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.foil_transfer_ne

/-- info: 'SkewCoframeRigidity.OneOneSplice.two_cap_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.two_cap_rigidity

/-- info: 'SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_empty

/-- info: 'SkewCoframeRigidity.OneOneSplice.splice_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.splice_connected

/-- info: 'SkewCoframeRigidity.OneOneSplice.algebraMap_schur_splice_phys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.algebraMap_schur_splice_phys

/-- info: 'SkewCoframeRigidity.OneOneSplice.observation_of_schur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.observation_of_schur_eq

/-- info: 'SkewCoframeRigidity.RowCap.Component.shifted_cap_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Component.shifted_cap_separation

/-- info: 'SkewCoframeRigidity.RowCap.Flags.block_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Flags.block_separation

/-- info: 'SkewCoframeRigidity.LastCut.last_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.LastCut.last_common_cut

/-- info: 'SkewCoframeRigidity.LastCut.PrefixData.last_cut_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.LastCut.PrefixData.last_cut_difference

/-- info: 'SkewCoframeRigidity.LastCut.ex_last_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.LastCut.ex_last_common_cut

/-- info: 'SkewCoframeRigidity.Exchange.exchange_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.exchange_cofactor

/-- info: 'SkewCoframeRigidity.Exchange.inclusive_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.inclusive_exchange

/-- info: 'SkewCoframeRigidity.Exchange.finite_exchange_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.finite_exchange_minors

/-- info: 'SkewCoframeRigidity.Exchange.finite_exchange_commutant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.finite_exchange_commutant

/-- info: 'SkewCoframeRigidity.Exchange.finite_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.finite_exchange

/-- info: 'SkewCoframeRigidity.Exchange.Point.q_eq_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.q_eq_order

/-- info: 'SkewCoframeRigidity.Exchange.Point.U_coeff_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.U_coeff_ne_zero_iff

/-- info: 'SkewCoframeRigidity.Exchange.Point.V_coeff_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.V_coeff_ne_zero_iff

/-- info: 'SkewCoframeRigidity.Periods.periodic_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.periodic_gcd

/-- info: 'SkewCoframeRigidity.Periods.first_nonzero_rowPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.first_nonzero_rowPoly

/-- info: 'SkewCoframeRigidity.Periods.periodic_gcd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.periodic_gcd_eq

/-- info: 'SkewCoframeRigidity.Periods.periodicMinor_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.periodicMinor_eq_iff

/-- info: 'SkewCoframeRigidity.Periods.dvd_gcd_of_periodicMinor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.dvd_gcd_of_periodicMinor_eq

/-- info: 'SkewCoframeRigidity.Periods.first_rejecting_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.first_rejecting_row

/-- info: 'SkewCoframeRigidity.Periods.remainders_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.remainders_zero_iff

/-- info: 'SkewCoframeRigidity.Periods.componentwise_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.componentwise_erasure

/-- info: 'SkewCoframeRigidity.Periods.componentwise_erasure_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.componentwise_erasure_of_ne

/-- info: 'SkewCoframeRigidity.Periods.coequal_cut_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.coequal_cut_window

/-- info: 'SkewCoframeRigidity.Chronological.chronological_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.chronological_periods

/-- info: 'SkewCoframeRigidity.Chronological.colorCount_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.colorCount_forward

/-- info: 'SkewCoframeRigidity.Chronological.colorCount_converse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.colorCount_converse

/-- info: 'SkewCoframeRigidity.Chronological.colorCount_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.colorCount_one

/-- info: 'SkewCoframeRigidity.Transfer.schurOf_eq_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.schurOf_eq_blocks

/-- info: 'SkewCoframeRigidity.Periods.rowPoly_map_eq_strictW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.rowPoly_map_eq_strictW

/-- info: 'SkewCoframeRigidity.OneOneSplice.derivative_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.derivative_obs

/-- info: 'SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_same_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_same_rows

/-- info: 'SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.two_cap_rigidity_normalized

/-- info: 'SkewCoframeRigidity.OneOneSplice.equal_data_of_splice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.equal_data_of_splice_eq

/-- info: 'SkewCoframeRigidity.OneOneSplice.zero_range_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.zero_range_ceiling

/-- info: 'SkewCoframeRigidity.OneOneSplice.betaCap_eq_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.betaCap_eq_cofactor

/-- info: 'SkewCoframeRigidity.OneOneSplice.normalized_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.normalized_cofactor

/-- info: 'SkewCoframeRigidity.OneOneSplice.numerator_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.numerator_rows

/-- info: 'SkewCoframeRigidity.OneOneSplice.numerator_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.numerator_cols

/-- info: 'SkewCoframeRigidity.OneOneSplice.prefix_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.prefix_solve

/-- info: 'SkewCoframeRigidity.OneOneSplice.schur_splice_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.schur_splice_shift

/-- info: 'SkewCoframeRigidity.OneOneSplice.one_cap_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.one_cap_not_enough

/-- info: 'SkewCoframeRigidity.OneOneSplice.cornerOf_prefixCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.cornerOf_prefixCap

/-- info: 'SkewCoframeRigidity.Exchange.Setting.ofSchurEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Setting.ofSchurEq

/-- info: 'SkewCoframeRigidity.Exchange.finite_exchange_commutant_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.finite_exchange_commutant_rat

/-- info: 'SkewCoframeRigidity.Exchange.Point.top_gap_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.top_gap_independent

/-- info: 'SkewCoframeRigidity.Exchange.Point.top_gap_tied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.top_gap_tied

/-- info: 'SkewCoframeRigidity.Exchange.Point.q_eq_order_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Exchange.Point.q_eq_order_of_nonempty

/-- info: 'SkewCoframeRigidity.Periods.sigma_eq_empty_iff_rowPoly_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.sigma_eq_empty_iff_rowPoly_eq_zero

/-- info: 'SkewCoframeRigidity.Periods.exists_erased_board_of_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.exists_erased_board_of_any

/-- info: 'SkewCoframeRigidity.Chronological.colorCount_converse_of_flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.colorCount_converse_of_flags

/-- info: 'SkewCoframeRigidity.Chronological.s_eq_of_colorCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.s_eq_of_colorCount_eq

/-- info: 'SkewCoframeRigidity.Chronological.chronological_periods_zero_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Chronological.chronological_periods_zero_fails

/-- info: 'SkewCoframeRigidity.LastCut.ex_prefix_last_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.LastCut.ex_prefix_last_common_cut

/-- info: 'SkewCoframeRigidity.RowCap.Component.shifted_cap_separation_of_firstRow_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.RowCap.Component.shifted_cap_separation_of_firstRow_ne

/-- info: 'SkewCoframeRigidity.Transfer.TransferHyp.normalized_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.TransferHyp.normalized_right

/-- info: 'SkewCoframeRigidity.Transfer.TransferHyp.span_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Transfer.TransferHyp.span_right

/-- info: 'SkewCoframeRigidity.OneOneSplice.derivative_display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.derivative_display

/-- info: 'SkewCoframeRigidity.OneOneSplice.betaCap_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.OneOneSplice.betaCap_none

/-- info: 'SkewCoframeRigidity.Periods.refineStep_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.refineStep_eq_self_iff

/-- info: 'SkewCoframeRigidity.Periods.refineStep_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.refineStep_lt

/-- info: 'SkewCoframeRigidity.Periods.g_dvd_refineStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.g_dvd_refineStep

/-- info: 'SkewCoframeRigidity.Periods.refineStep_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.refineStep_pos

/-- info: 'SkewCoframeRigidity.Periods.refine_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.refine_terminates

/-- info: 'SkewCoframeRigidity.Periods.refine_terminates_from_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.refine_terminates_from_q

/-- info: 'SkewCoframeRigidity.Periods.q_initial_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.q_initial_multiple

/-- info: 'SkewCoframeRigidity.Periods.remaindersVanish_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.remaindersVanish_iff

/-- info: 'SkewCoframeRigidity.Periods.residue_isGapZeroUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.residue_isGapZeroUnion

/-- info: 'SkewCoframeRigidity.Periods.residue_erasure_setting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.residue_erasure_setting

/-- info: 'SkewCoframeRigidity.Periods.erased_support_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.erased_support_bits

/-- info: 'SkewCoframeRigidity.Periods.erased_support_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.erased_support_sets

/-- info: 'SkewCoframeRigidity.Periods.hooks_refine_from_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.hooks_refine_from_q

/-- info: 'SkewCoframeRigidity.Periods.hooks_refine_from_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.hooks_refine_from_two

/-- info: 'SkewCoframeRigidity.Periods.hooks_residue_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.hooks_residue_erasure

/-- info: 'SkewCoframeRigidity.Periods.hooks_residue_erasure_schur_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.hooks_residue_erasure_schur_ne

/-- info: 'SkewCoframeRigidity.Periods.hooks_own_common_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCoframeRigidity.Periods.hooks_own_common_flags
