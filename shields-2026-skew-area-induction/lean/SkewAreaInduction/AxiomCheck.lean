import SkewAreaInduction.MainStatement
import SkewAreaInduction.PeriodComparison
import SkewAreaInduction.ChildKeys
import SkewAreaInduction.RibbonInnerGap
import SkewAreaInduction.KeyAssembly
import SkewAreaInduction.FullWindowBoundary
import SkewAreaInduction.OwnerPartition
import SkewAreaInduction.FeasibleMinors
import SkewAreaInduction.ChartDecoding
import SkewAreaInduction.CoframeProducts
import SkewAreaInduction.InactiveWrapper
import SkewAreaInduction.LowerAnchor
import SkewAreaInduction.LeastSiteGeometry
import SkewAreaInduction.AlignedCover
import SkewAreaInduction.CapMultiplier
import SkewAreaInduction.CurrentRootTransport
import SkewAreaInduction.ModularCaps
import SkewAreaInduction.SingletonReturns
import SkewAreaInduction.PrivateInsertionGeometry
import SkewAreaInduction.MixedAdmission
import SkewAreaInduction.MarkedCapWeights
import SkewAreaInduction.QuartetWitness
import SkewAreaInduction.SingleAnchorRestoration
import SkewAreaInduction.AnchorCapDeterminant
import SkewAreaInduction.AnchorHeadResidue
import SkewAreaInduction.AnchorEventResponse
import SkewAreaInduction.PathOriginal
import SkewAreaInduction.PathOrientation
import SkewAreaInduction.PathResonance

/-!
# Axiom guard

Formalizes `problem-statement.txt`, «Formalization requirements» (requirement 8): every headline
declaration of the development depends only on the three standard axioms `propext`,
`Classical.choice` and `Quot.sound`, so that none rests on `sorryAx`, on an added `axiom`, or on
`Lean.ofReduceBool`.  Each `#guard_msgs in #print axioms X` fails the build if the axioms of `X`
change.

This module is not imported by the root `SkewAreaInduction`.

Sorry-free.
-/

/-- info: 'SkewAreaInduction.SkewShape.ElemEquiv.schurEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SkewShape.ElemEquiv.schurEquiv

/-- info: 'SkewAreaInduction.SkewShape.ElemEquiv.schurPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SkewShape.ElemEquiv.schurPoly_eq

/-- info: 'SkewAreaInduction.globalClassification_iff_schurPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_iff_schurPoly

/-- info: 'SkewAreaInduction.globalClassification_iff_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_iff_completeness

/-- info: 'SkewAreaInduction.globalClassification_iff_terminalRigidityAndKeyInvariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_iff_terminalRigidityAndKeyInvariance

/-- info: 'SkewAreaInduction.globalClassification_iff_commonPresentations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_iff_commonPresentations

/-- info: 'SkewAreaInduction.globalClassification_iff_forall_jointPackage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_iff_forall_jointPackage

/-- info: 'SkewAreaInduction.globalClassification_of_base_of_areaSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_of_base_of_areaSteps

/-- info: 'SkewAreaInduction.globalClassification_of_areaSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_of_areaSteps

/-- info: 'SkewAreaInduction.schurFn_eq_iff_schurPoly_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.schurFn_eq_iff_schurPoly_eq

/-- info: 'SkewAreaInduction.SkewShape.map_schurPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SkewShape.map_schurPoly

/-- info: 'SkewAreaInduction.schurPoly_isSymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.schurPoly_isSymmetric

/-- info: 'SkewAreaInduction.SkewShape.schurPoly_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SkewShape.schurPoly_eq_sum

/-- info: 'SkewAreaInduction.exists_skewShape_of_isSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.exists_skewShape_of_isSkew

/-- info: 'SkewAreaInduction.SkewShape.exists_rotate_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SkewShape.exists_rotate_cells

/-- info: 'SkewAreaInduction.mvwEquiv_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.mvwEquiv_equivalence

/-- info: 'SkewAreaInduction.MvWEquiv.isConnectedSkew_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.MvWEquiv.isConnectedSkew_iff

/-- info: 'SkewAreaInduction.MvWEquiv.cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.MvWEquiv.cellSchur_eq

/-- info: 'SkewAreaInduction.cellSchur_compose_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.cellSchur_compose_of_cellSchur_eq

/-- info: 'SkewAreaInduction.cellSchur_reverse_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.cellSchur_reverse_of_cellSchur_eq

/-- info: 'SkewAreaInduction.cellSchur_rotate_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.cellSchur_rotate_invariant

/-- info: 'SkewAreaInduction.completeness_of_commonPresentations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.completeness_of_commonPresentations

/-- info: 'SkewAreaInduction.completeness_of_terminalRigidityAndKeyInvariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.completeness_of_terminalRigidityAndKeyInvariance

/-- info: 'SkewAreaInduction.completeness_iff_terminalRigidityAndKeyInvariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.completeness_iff_terminalRigidityAndKeyInvariance

/-- info: 'SkewAreaInduction.completeness_iff_commonPresentations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.completeness_iff_commonPresentations

/-- info: 'SkewAreaInduction.completeness_iff_towersExhaustClasses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.completeness_iff_towersExhaustClasses

/-- info: 'SkewAreaInduction.card_eq_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.card_eq_of_cellSchur_eq

/-- info: 'SkewAreaInduction.terminalRigidityLE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.terminalRigidityLE_iff

/-- info: 'SkewAreaInduction.terminalRigidityAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.terminalRigidityAt_iff

/-- info: 'SkewAreaInduction.jointPackage_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.jointPackage_succ

/-- info: 'SkewAreaInduction.forall_jointPackage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.forall_jointPackage_iff

/-- info: 'SkewAreaInduction.terminalRigidityAndKeyInvariance_of_base_of_areaSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.terminalRigidityAndKeyInvariance_of_base_of_areaSteps

/-- info: 'SkewAreaInduction.commonPresentations_of_areaSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.commonPresentations_of_areaSteps

/-- info: 'SkewAreaInduction.jointBelow_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.jointBelow_succ_iff

/-- info: 'SkewAreaInduction.ribbon_period_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.ribbon_period_rigidity

/-- info: 'SkewRibbonRecognition.recognition_final_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_final_marked

/-- info: 'SkewAreaInduction.ribbonRecognition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.ribbonRecognition

/-- info: 'SkewAreaInduction.ribbonEqualPeriodRecognition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.ribbonEqualPeriodRecognition

/-- info: 'SkewAreaInduction.key_eq_of_lineInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.key_eq_of_lineInner

/-- info: 'SkewAreaInduction.key_eq_of_mem_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.key_eq_of_mem_fiber

/-- info: 'SkewAreaInduction.keyInvarianceAt_succ_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.keyInvarianceAt_succ_of_cases

/-- info: 'SkewAreaInduction.globalClassification_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_of_cases

/-- info: 'SkewAreaInduction.exists_component_two_le_card_of_not_discrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.exists_component_two_le_card_of_not_discrete

/-- info: 'SkewAreaInduction.singleton_mem_edgeComponents_of_discrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.singleton_mem_edgeComponents_of_discrete

/-- info: 'SkewAreaInduction.exists_child_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.exists_child_eq

/-- info: 'SkewAreaInduction.uniform_of_eqvGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.uniform_of_eqvGen

/-- info: 'SkewAreaInduction.key_eq_of_child_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.key_eq_of_child_key

/-- info: 'SkewAreaInduction.key_eq_of_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.key_eq_of_probes

/-- info: 'SkewAreaInduction.exists_inner_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.exists_inner_child

/-- info: 'SkewAreaInduction.card_compose_component_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.card_compose_component_lt

/-- info: 'SkewAreaInduction.nonsingleton_key_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.nonsingleton_key_strong

/-- info: 'SkewAreaInduction.nonsingletonCaseKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.nonsingletonCaseKey

/-- info: 'SkewMarkedFactor.discrete_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewMarkedFactor.discrete_transport

/-- info: 'SkewAreaInduction.discreteTransportProbes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteTransportProbes

/-- info: 'SkewAreaInduction.discreteEqualPeriodStrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteEqualPeriodStrong

/-- info: 'SkewAreaInduction.discreteOuterEqualPeriod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteOuterEqualPeriod

/-- info: 'SkewAreaInduction.discreteStrictDivisibleExcluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteStrictDivisibleExcluded

/-- info: 'SkewAreaInduction.row_transport_exponent_eq_card_zero_gaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.row_transport_exponent_eq_card_zero_gaps

/-- info: 'SkewAreaInduction.ribbon_inner_no_zero_row_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.ribbon_inner_no_zero_row_gap

/-- info: 'SkewAreaInduction.ribbon_inner_no_zero_row_gap_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.ribbon_inner_no_zero_row_gap_readout

/-- info: 'SkewAreaInduction.o1_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.o1_excluded

/-- info: 'SkewAreaInduction.ribbon_inner_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ribbon_inner_inventory

/-- info: 'SkewAreaInduction.ribbon_inner_inventory_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ribbon_inner_inventory_readout

/-- info: 'SkewAreaInduction.ribbon_inner_uniform_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ribbon_inner_uniform_readout

/-- info: 'SkewCornerDescent.fullWindow_boundary_proper_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewCornerDescent.fullWindow_boundary_proper_root

/-- info: 'SkewAreaInduction.landed_fullWindow_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.landed_fullWindow_boundary

/-- info: 'SkewAreaInduction.landed_fullWindow_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.landed_fullWindow_root

/-- info: 'SkewAreaInduction.discreteStrictFullWindowExcluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.discreteStrictFullWindowExcluded

/-- info: 'SkewAreaInduction.discreteStrictFullWindowExcluded_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.discreteStrictFullWindowExcluded_vertical

/-- info: 'SkewAreaInduction.lower_ribbon_child_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.lower_ribbon_child_landing

/-- info: 'SkewAreaInduction.discreteStrictFullWindowExcluded_of_lower_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.discreteStrictFullWindowExcluded_of_lower_child

/-- info: 'SkewAreaInduction.primitivePeriodComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.primitivePeriodComparison

/-- info: 'SkewAreaInduction.strict_discrete_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.strict_discrete_parent

/-- info: 'SkewAreaInduction.discreteStrictNondivisibleExcluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteStrictNondivisibleExcluded

/-- info: 'SkewAreaInduction.discreteStrictExcluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteStrictExcluded

/-- info: 'SkewAreaInduction.keyInvarianceAt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.keyInvarianceAt_succ

/-- info: 'SkewAreaInduction.jointPackage_succ_of_restore_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.jointPackage_succ_of_restore_exists

/-- info: 'SkewAreaInduction.discreteCaseKey_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.discreteCaseKey_of_strict

/-- info: 'SkewAreaInduction.globalClassification_of_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.globalClassification_of_obligations

/-- info: 'SkewAreaInduction.owner_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.owner_partition

/-- info: 'SkewAreaInduction.area_of_native_flag_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.area_of_native_flag_deletion

/-- info: 'SkewAreaInduction.pderiv_profile_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.pderiv_profile_schur

/-- info: 'SkewAreaInduction.profile_deleted_minor_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.profile_deleted_minor_ne_zero_iff

/-- info: 'SkewAreaInduction.proper_chart_of_native_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.proper_chart_of_native_words

/-- info: 'SkewAreaInduction.InactiveWrapper.prefix_area_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.InactiveWrapper.prefix_area_eq

/-- info: 'SkewAreaInduction.mem_fiber_of_strict_lower_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.mem_fiber_of_strict_lower_mate

/-- info: 'SkewAreaInduction.exists_unique_lower_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.exists_unique_lower_anchor

/-- info: 'SkewAreaInduction.lower_anchor_mem_fiber_and_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.lower_anchor_mem_fiber_and_chart

/-- info: 'SkewAreaInduction.strict_least_site_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.strict_least_site_realization

/-- info: 'SkewAreaInduction.decode_normalized_coframe_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.decode_normalized_coframe_product

/-- info: 'SkewAreaInduction.SingletonGeometry.proper_chart_of_aligned_cofaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SingletonGeometry.proper_chart_of_aligned_cofaces

/-- info: 'SkewAreaInduction.CoherentRestoredCover.proper_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.CoherentRestoredCover.proper_chart

/-- info: 'SkewAreaInduction.splice_multiplier_vars_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.splice_multiplier_vars_le

/-- info: 'SkewAreaInduction.mem_fiber_of_current_rooted_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.mem_fiber_of_current_rooted_mate

/-- info: 'SkewAreaInduction.restore_exists_of_owner_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.restore_exists_of_owner_handlers

/-- info: 'SkewAreaInduction.fixed_cap_rigidity_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.fixed_cap_rigidity_of_dvd

/-- info: 'SkewAreaInduction.fixed_left_bare_observer_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.fixed_left_bare_observer_rigidity

/-- info: 'SkewAreaInduction.fixed_right_bare_observer_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.fixed_right_bare_observer_rigidity

/-- info: 'SkewAreaInduction.strict_singleton_full_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.strict_singleton_full_packet

/-- info: 'SkewAreaInduction.SingletonFullPacket.mem_fiber_of_aligned_mate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SingletonFullPacket.mem_fiber_of_aligned_mate

/-- info: 'SkewAreaInduction.SingletonFullPacket.root_witness_of_aligned_mate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.SingletonFullPacket.root_witness_of_aligned_mate

/-- info: 'SkewAreaInduction.proper_chart_of_periodic_private_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.proper_chart_of_periodic_private_pairs

/-- info: 'SkewAreaInduction.BufferedPrivateInsertion.area_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.BufferedPrivateInsertion.area_ledger

/-- info: 'SkewAreaInduction.pure_mate_run_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.pure_mate_run_inventory

/-- info: 'SkewAreaInduction.pure_repeated_two_run_one_entrance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.pure_repeated_two_run_one_entrance

/-- info: 'SkewAreaInduction.pure_repeated_two_run_exact_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.pure_repeated_two_run_exact_normalized

/-- info: 'SkewAreaInduction.unit_free_mixed_run_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewAreaInduction.unit_free_mixed_run_inventory

/-- info: 'SkewAreaInduction.cell_strict_half_of_cellSchur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.cell_strict_half_of_cellSchur_eq

/-- info: 'SkewAreaInduction.markedCapExpansion_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.markedCapExpansion_right

/-- info: 'SkewAreaInduction.cellHalfBand_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.cellHalfBand_rank

/-- info: 'SkewAreaInduction.halfBand_multiset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.halfBand_multiset_eq

/-- info: 'SkewAreaInduction.cellHalfBand_ordered_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.cellHalfBand_ordered_products

/-- info: 'SkewAreaInduction.quartet_exists_rooted_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.quartet_exists_rooted_witness

/-- info: 'SkewAreaInduction.restore_single_anchor_two_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.restore_single_anchor_two_periods

/-- info: 'SkewAreaInduction.literal_anchor_of_native_lower_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.literal_anchor_of_native_lower_cap

/-- info: 'SkewAreaInduction.literal_head_of_capped_residue_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.literal_head_of_capped_residue_ratio

/-- info: 'SkewAreaInduction.selected_incoming_cap_of_first_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.selected_incoming_cap_of_first_head

/-- info: 'SkewAreaInduction.PathRun.own_edge_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.own_edge_faithful

/-- info: 'SkewAreaInduction.PathRun.original_eq_of_minors_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.original_eq_of_minors_eq

/-- info: 'SkewAreaInduction.PathRun.original_eq_or_rotate_of_minors_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.original_eq_or_rotate_of_minors_eq

/-- info: 'SkewAreaInduction.selected_first_event_distinct_positive_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.selected_first_event_distinct_positive_residue

/-- info: 'SkewAreaInduction.ContinuantPath.boundary_of_free_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ContinuantPath.boundary_of_free_cap

/-- info: 'SkewAreaInduction.PathRun.original_eq_of_free_cap_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.original_eq_of_free_cap_aligned

/-- info: 'SkewAreaInduction.original_eq_of_single_anchor_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.original_eq_of_single_anchor_tail

/-- info: 'SkewAreaInduction.PathRun.OriginalPath.exists_rotate_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.OriginalPath.exists_rotate_minors

/-- info: 'SkewAreaInduction.ContinuantPath.equal_end_boundary_of_free_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ContinuantPath.equal_end_boundary_of_free_cap

/-- info: 'SkewAreaInduction.ContinuantPath.resonant_interior_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.ContinuantPath.resonant_interior_word

/-- info: 'SkewAreaInduction.literal_original_of_single_anchor_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.literal_original_of_single_anchor_tail

/-- info: 'SkewAreaInduction.PathRun.original_eq_or_rotate_of_free_cap_nonresonant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewAreaInduction.PathRun.original_eq_or_rotate_of_free_cap_nonresonant
