/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.AlmostBorder
import SkewPeriodComparison.Arithmetic
import SkewPeriodComparison.AtomInventory
import SkewPeriodComparison.AtomInventoryWindows
import SkewPeriodComparison.Bell
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.EndpointCofactor
import SkewPeriodComparison.ExactHighIdentity
import SkewPeriodComparison.GradedDegree
import SkewPeriodComparison.ModularSaturation
import SkewPeriodComparison.NilpotentKernel
import SkewPeriodComparison.OoCovariance
import SkewPeriodComparison.OoPositiveGauge
import SkewPeriodComparison.CompositionBridge
import SkewPeriodComparison.OutsideDeterminant
import SkewPeriodComparison.RibbonWindow
import SkewPeriodComparison.RootedTransport
import SkewPeriodComparison.RowCollapse

/-!
# Axiom guards

Pins the axiom footprint of every headline declaration of the tree.  Each guard fails the build if
the footprint grows or shrinks.  The root `SkewPeriodComparison` does not import this module.

Sorry-free.
-/

/-- info: 'SkewPeriodComparison.cofactor_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.cofactor_expansion

/-- info: 'SkewPeriodComparison.cofactor_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.cofactor_primitive

/-- info: 'SkewPeriodComparison.cofactor_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.cofactor_irreducible

/-- info: 'SkewPeriodComparison.modified_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.modified_map

/-- info: 'SkewPeriodComparison.finite_caps_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.finite_caps_row

/-- info: 'SkewPeriodComparison.finite_caps_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.finite_caps_spans

/-- info: 'SkewPeriodComparison.corner_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.corner_transport

/-- info: 'SkewPeriodComparison.corner_transport_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.corner_transport_multiplicity

/-- info: 'SkewPeriodComparison.alpha_row_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.alpha_row_candidate

/-- info: 'GluingCore.outer_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GluingCore.outer_minimal

/-- info: 'GluingCore.beta_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GluingCore.beta_reduction

/-- info: 'SkewPeriodComparison.terminalRigidity_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.terminalRigidity_iff

/-- info: 'SkewPeriodComparison.rootedKeyInvariance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.rootedKeyInvariance_iff

/-- info: 'SkewPeriodComparison.restoration_and_key_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.restoration_and_key_iff

/-- info: 'SkewPeriodComparison.rooted_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.rooted_finish

/-- info: 'SkewPeriodComparison.conditional_coverage_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.conditional_coverage_probes

/-- info: 'SkewPeriodComparison.pivot_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.pivot_mismatch

/-- info: 'SkewPeriodComparison.window_tops_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.window_tops_pos

/-- info: 'SkewPeriodComparison.ker_factorially_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.ker_factorially_closed

/-- info: 'SkewPeriodComparison.hall_ker_factorially_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.hall_ker_factorially_closed

/-- info: 'SkewPeriodComparison.grading_shape_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.grading_shape_eq

/-- info: 'SkewPeriodComparison.graded_degree_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.graded_degree_dvd

/-- info: 'SkewPeriodComparison.iterate_pow_char_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.iterate_pow_char_div

/-- info: 'SkewPeriodComparison.iterate_hallDerivationR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.iterate_hallDerivationR

/-- info: 'SkewPeriodComparison.endpoint_cofactor_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.endpoint_cofactor_identity

/-- info: 'SkewPeriodComparison.rowCollapse_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.rowCollapse_natDegree

/-- info: 'SkewPeriodComparison.windowSum_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.windowSum_self

/-- info: 'SkewPeriodComparison.windowSum_one_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.windowSum_one_end

/-- info: 'SkewPeriodComparison.windowSum_two_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.windowSum_two_end

/-- info: 'SkewPeriodComparison.hallDerivationR_isLocallyNilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.hallDerivationR_isLocallyNilpotent

/-- info: 'SkewPeriodComparison.oo_hall_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.oo_hall_covariance

/-- info: 'SkewPeriodComparison.oo_weighted_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.oo_weighted_covariance

/-- info: 'SkewPeriodComparison.ooGamma_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.ooGamma_recurrence

/-- info: 'SkewPeriodComparison.mixed_covariance_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.mixed_covariance_paper

/-- info: 'SkewPeriodComparison.ordTheta_eq_period_sub_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.ordTheta_eq_period_sub_span

/-- info: 'SkewPeriodComparison.oo_positive_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.oo_positive_gauge

/-- info: 'SkewPeriodComparison.oo_positive_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.oo_positive_pullback

/-- info: 'SkewPeriodComparison.compositionMap_eq_modified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.compositionMap_eq_modified

/-- info: 'SkewPeriodComparison.OutsideDeterminant.setDet_eq_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.OutsideDeterminant.setDet_eq_outside

/-- info: 'SkewPeriodComparison.OutsideDeterminant.cellSchur_eq_outside_discrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.OutsideDeterminant.cellSchur_eq_outside_discrete

/-- info: 'SkewPeriodComparison.AlmostBorder.almost_border' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.AlmostBorder.almost_border

/-- info: 'SkewPeriodComparison.exact_high_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.exact_high_identity

/-- info: 'SkewPeriodComparison.content_eq_of_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.content_eq_of_identity

/-- info: 'SkewPeriodComparison.top_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.top_coeff_eq

/-- info: 'SkewPeriodComparison.modular_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewPeriodComparison.modular_saturation

/--
info: 'SkewPeriodComparison.AtomInventoryWindows.window_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SkewPeriodComparison.AtomInventoryWindows.window_inventory
