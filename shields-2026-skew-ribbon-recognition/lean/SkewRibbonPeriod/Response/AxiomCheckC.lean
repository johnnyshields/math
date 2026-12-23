-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/AxiomCheckC.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Poles.WeakSign
import SkewRibbonPeriod.Poles.WeakSignBasic
import SkewRibbonPeriod.Poles.WeakSignBlocks
import SkewRibbonPeriod.Poles.WeakSignCorner
import SkewRibbonPeriod.Poles.WeakSignSpecialization
import SkewRibbonPeriod.Response.AnnihilatorCompat
import SkewRibbonPeriod.Response.BlockInverse
import SkewRibbonPeriod.Response.CapBridge
import SkewRibbonPeriod.Response.CapInstance
import SkewRibbonPeriod.Response.CapModel
import SkewRibbonPeriod.Response.ClockCommutators
import SkewRibbonPeriod.Response.DetDerivation
import SkewRibbonPeriod.Response.FirstResponse
import SkewRibbonPeriod.Response.FractionDerivation
import SkewRibbonPeriod.Response.GradientProduct
import SkewRibbonPeriod.Response.Limits
import SkewRibbonPeriod.Response.NuOrder
import SkewRibbonPeriod.Response.RowExpansion
import SkewRibbonPeriod.Response.RowRepresentation
import SkewRibbonPeriod.Response.SchurGradient
import SkewRibbonPeriod.Response.SeriesQuotient
import SkewRibbonPeriod.Response.ShiftedGradient
import SkewRibbonPeriod.WholeSign.ShiftHeights
import SkewRibbonPeriod.WholeSign.ShiftSign
import SkewRibbonPeriod.WholeSign.ShiftSignCol
import SkewRibbonPeriod.WholeSign.ShiftSignRow
import SkewRibbonPeriod.WholeSign.ShiftSlide

/-!
# Exact axiom footprint guards for the response, pole and whole-sign modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.connected_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.connected_step

/-- info: 'SkewRibbonPeriod.weak_sign_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.weak_sign_real

/-- info: 'SkewRibbonPeriod.etaSum_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_eq_card

/-- info: 'SkewRibbonPeriod.hR_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.hR_of_pos

/-- info: 'SkewRibbonPeriod.hR_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.hR_of_neg

/-- info: 'SkewRibbonPeriod.hR_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.hR_zero

/-- info: 'SkewRibbonPeriod.abs_hR_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.abs_hR_le

/-- info: 'SkewRibbonPeriod.etaSum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_split

/-- info: 'SkewRibbonPeriod.det_wMat_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.det_wMat_split

/-- info: 'SkewRibbonPeriod.etaSum_eq_off_add_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_eq_off_add_diag

/-- info: 'SkewRibbonPeriod.etaSum_succ_of_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_succ_of_diag

/-- info: 'SkewRibbonPeriod.aeval_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.aeval_hh

/-- info: 'SkewRibbonPeriod.aeval_jtMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.aeval_jtMatrix_det

/-- info: 'SkewRibbonPeriod.jtMatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.jtMatrix_det_ne_zero

/-- info: 'SkewRibbonPeriod.weak_sign_simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.weak_sign_simultaneous

/-- info: 'SkewRibbonPeriod.Response.annihilator_clock_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.annihilator_clock_clock

/-- info: 'SkewRibbonPeriod.Response.annihilator_hall_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.annihilator_hall_clock

/-- info: 'SkewRibbonPeriod.Response.fromBlocks_inverse_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fromBlocks_inverse_explicit

/-- info: 'SkewRibbonPeriod.Response.exists_inv_retMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.exists_inv_retMat

/-- info: 'SkewRibbonPeriod.Response.Small.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.sum

/-- info: 'SkewRibbonPeriod.Response.small_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.small_const

/-- info: 'SkewRibbonPeriod.Response.proj_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.proj_first_order

/-- info: 'SkewRibbonPeriod.Response.hnu_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hnu_of_ne

/-- info: 'SkewRibbonPeriod.Response.hnu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hnu_zero

/-- info: 'SkewRibbonPeriod.Response.hnu_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hnu_of_neg

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.mat_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.mat_submatrix

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.sum_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.sum_rows

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.isProj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.isProj_iff

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.lift_rowEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.lift_rowEquiv

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.proj_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.proj_exists

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capRhs_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capRhs_small

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.SmallMat.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.SmallMat.mul

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.SmallMat.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.SmallMat.add

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.SmallMat.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.SmallMat.neg

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.smallMat_map_cK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.smallMat_map_cK

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.SmallMat.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.SmallMat.mono

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capVector_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capVector_bound

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.proj_first_order_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.proj_first_order_setup

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capVector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capVector_limit

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capResidual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capResidual_zero

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capResidual_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capResidual_G

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capL_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capL_const

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capLInf_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capLInf_const

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capL_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capL_close

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_first_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_first_response

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_first_response_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_first_response_gen

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.upper_reference_differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.upper_reference_differences

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lower_reference_differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lower_reference_differences

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_filter_union_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_filter_union_disjoint

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.zref_disjoint_I₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.zref_disjoint_I₀

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.zref_disjoint_C₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.zref_disjoint_C₀

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.refHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.refHeight_eq

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_filter_gt_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_filter_gt_erase

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_filter_gt_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_filter_gt_insert

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.upperHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.upperHeight_eq

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lowRefHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lowRefHeight_eq

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_lowRefRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_lowRefRows

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_lowRefCols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_lowRefCols

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_le_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_le_eq

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_refRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_refRows

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.card_refCols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.card_refCols

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lowerHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lowerHeight_eq

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.hD_pos_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.hD_pos_upper

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.hD_pos_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.hD_pos_lower

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.upper_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.upper_component

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lower_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lower_component

/-- info: 'SkewRibbonPeriod.Response.derivation_ext_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_ext_hh

/-- info: 'SkewRibbonPeriod.Response.intCast_mul_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.intCast_mul_eq_smul

/-- info: 'SkewRibbonPeriod.Response.weightDer_hh_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.weightDer_hh_smul

/-- info: 'SkewRibbonPeriod.Response.clockDer_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.clockDer_hh

/-- info: 'SkewRibbonPeriod.Response.weightDer_one_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.weightDer_one_hh

/-- info: 'SkewRibbonPeriod.Response.hallDer_one_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_one_hh

/-- info: 'SkewRibbonPeriod.Response.commutator_hall_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.commutator_hall_clock

/-- info: 'SkewRibbonPeriod.Response.commutator_clock_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.commutator_clock_clock

/-- info: 'SkewRibbonPeriod.Response.derivation_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_prod

/-- info: 'SkewRibbonPeriod.Response.prod_replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.prod_replace

/-- info: 'SkewRibbonPeriod.Response.derivation_det_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_det_col

/-- info: 'SkewRibbonPeriod.Response.derivation_det_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_det_row

/-- info: 'SkewRibbonPeriod.Response.det_updateCol_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.det_updateCol_expand

/-- info: 'SkewRibbonPeriod.Response.det_updateRow_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.det_updateRow_expand

/-- info: 'SkewRibbonPeriod.Response.sum_updateRow_eq_sum_updateCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.sum_updateRow_eq_sum_updateCol

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.smallPS_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.smallPS_monomial

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.smallPS_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.smallPS_sum

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.C_mul_monomial'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.C_mul_monomial'

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.map_monomial_cK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.map_monomial_cK

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.numer_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.numer_expansion

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.first_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.first_response

/-- info: 'SkewRibbonPeriod.Response.quotDer_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.quotDer_congr

/-- info: 'SkewRibbonPeriod.Response.fracFun_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracFun_div

/-- info: 'SkewRibbonPeriod.Response.fracFun_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracFun_add

/-- info: 'SkewRibbonPeriod.Response.fracFun_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracFun_mul

/-- info: 'SkewRibbonPeriod.Response.fracFun_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracFun_smul

/-- info: 'SkewRibbonPeriod.Response.fracDer_algebraMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracDer_algebraMap

/-- info: 'SkewRibbonPeriod.Response.gradK_iota_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.gradK_iota_hh

/-- info: 'SkewRibbonPeriod.Response.srcMat_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.srcMat_unit

/-- info: 'SkewRibbonPeriod.Response.gradK_srcF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.gradK_srcF

/-- info: 'SkewRibbonPeriod.Response.gradient_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.gradient_product

/-- info: 'SkewRibbonPeriod.Response.Tends.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Tends.add

/-- info: 'SkewRibbonPeriod.Response.Tends.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Tends.neg

/-- info: 'SkewRibbonPeriod.Response.Tends.of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Tends.of_small

/-- info: 'SkewRibbonPeriod.Response.tends_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.tends_const

/-- info: 'SkewRibbonPeriod.Response.Tends.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Tends.mul

/-- info: 'SkewRibbonPeriod.Response.firstCoeff_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.firstCoeff_of_expansion

/-- info: 'SkewRibbonPeriod.Response.Small.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.zero

/-- info: 'SkewRibbonPeriod.Response.Small.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.add

/-- info: 'SkewRibbonPeriod.Response.Small.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.neg

/-- info: 'SkewRibbonPeriod.Response.Small.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.sub

/-- info: 'SkewRibbonPeriod.Response.Small.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.mono

/-- info: 'SkewRibbonPeriod.Response.small_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.small_iff

/-- info: 'SkewRibbonPeriod.Response.Small.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.Small.mul

/-- info: 'SkewRibbonPeriod.Response.nuS_mul_tinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.nuS_mul_tinv

/-- info: 'SkewRibbonPeriod.Response.small_tinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.small_tinv

/-- info: 'SkewRibbonPeriod.Response.small_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.small_coe

/-- info: 'SkewRibbonPeriod.Response.small_coe_of_constantCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.small_coe_of_constantCoeff

/-- info: 'SkewRibbonPeriod.Response.exists_inv_nuAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.exists_inv_nuAdd

/-- info: 'SkewRibbonPeriod.Response.map_linK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.map_linK

/-- info: 'SkewRibbonPeriod.Response.lin_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lin_add

/-- info: 'SkewRibbonPeriod.Response.lin_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lin_sub

/-- info: 'SkewRibbonPeriod.Response.lin_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lin_mul

/-- info: 'SkewRibbonPeriod.Response.smallPS_lin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.smallPS_lin

/-- info: 'SkewRibbonPeriod.Response.lin_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lin_sdiff

/-- info: 'SkewRibbonPeriod.Response.lin_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.lin_congr

/-- info: 'SkewRibbonPeriod.Response.term_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.term_identity

/-- info: 'SkewRibbonPeriod.Response.smallPS_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.smallPS_C

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.row_first_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.row_first_response

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.row_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.row_representation

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.proj_const_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.proj_const_limit

/-- info: 'SkewRibbonPeriod.Response.derivation_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_dotProduct

/-- info: 'SkewRibbonPeriod.Response.derivation_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_mulVec

/-- info: 'SkewRibbonPeriod.Response.derivation_matrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_matrix_mul

/-- info: 'SkewRibbonPeriod.Response.derivation_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_inv

/-- info: 'SkewRibbonPeriod.Response.derivation_schur_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.derivation_schur_complement

/-- info: 'SkewRibbonPeriod.Response.SmallPS.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.add

/-- info: 'SkewRibbonPeriod.Response.SmallPS.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.neg

/-- info: 'SkewRibbonPeriod.Response.SmallPS.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.sub

/-- info: 'SkewRibbonPeriod.Response.SmallPS.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.mono

/-- info: 'SkewRibbonPeriod.Response.SmallPS.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.mul

/-- info: 'SkewRibbonPeriod.Response.smallPS_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.smallPS_map

/-- info: 'SkewRibbonPeriod.Response.SmallPS.quot_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.SmallPS.quot_order

/-- info: 'SkewRibbonPeriod.Response.hT1_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hT1_aux

/-- info: 'SkewRibbonPeriod.Response.first_order_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.first_order_quotient

/-- info: 'SkewRibbonPeriod.Response.hallDer_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_hh

/-- info: 'SkewRibbonPeriod.Response.weightDer_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.weightDer_hh

/-- info: 'SkewRibbonPeriod.Response.hallDer_jtMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_jtMatrix

/-- info: 'SkewRibbonPeriod.Response.hallDer_jtMatrix'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_jtMatrix'

/-- info: 'SkewRibbonPeriod.Response.hallDer_det_eq_sum_rowShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_det_eq_sum_rowShift

/-- info: 'SkewRibbonPeriod.Response.hallDer_det_eq_sum_colShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hallDer_det_eq_sum_colShift

/-- info: 'SkewRibbonPeriod.Response.sum_rowShift_eq_sum_colShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.sum_rowShift_eq_sum_colShift

/-- info: 'SkewRibbonPeriod.Response.weightDer_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.weightDer_det

/-- info: 'SkewRibbonPeriod.Response.clockDer_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.clockDer_det

/-- info: 'SkewRibbonPeriod.card_gt_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_gt_pred

/-- info: 'SkewRibbonPeriod.card_gt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_gt_split

/-- info: 'SkewRibbonPeriod.card_ge_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_ge_split

/-- info: 'SkewRibbonPeriod.card_ge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_ge_eq

/-- info: 'SkewRibbonPeriod.row_height_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.row_height_form

/-- info: 'SkewRibbonPeriod.col_height_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.col_height_form

/-- info: 'SkewRibbonPeriod.etaSum_add_upperPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_add_upperPairs

/-- info: 'SkewRibbonPeriod.pairCount_replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pairCount_replace

/-- info: 'SkewRibbonPeriod.card_gt_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_gt_ge

/-- info: 'SkewRibbonPeriod.card_gt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_gt_le

/-- info: 'SkewRibbonPeriod.jtMatrix_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.jtMatrix_dual

/-- info: 'SkewRibbonPeriod.etaSum_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.etaSum_dual

/-- info: 'SkewRibbonPeriod.det_updateCol_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.det_updateCol_dual

/-- info: 'SkewRibbonPeriod.ColShift.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ColShift.dual

/-- info: 'SkewRibbonPeriod.card_filter_rev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_filter_rev

/-- info: 'SkewRibbonPeriod.colShift_sign_simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.colShift_sign_simultaneous

/-- info: 'SkewRibbonPeriod.RowShift.exists_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.RowShift.exists_slide

/-- info: 'SkewRibbonPeriod.slide_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.slide_strictAnti

/-- info: 'SkewRibbonPeriod.slide_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.slide_feasible

/-- info: 'SkewRibbonPeriod.slide_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.slide_data

/-- info: 'SkewRibbonPeriod.card_lt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.card_lt_split

/-- info: 'SkewRibbonPeriod.RowShift.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.RowShift.core

/-- info: 'SkewRibbonPeriod.rowShift_sign_simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.rowShift_sign_simultaneous

/-- info: 'SkewRibbonPeriod.slideList_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.slideList_zero

/-- info: 'SkewRibbonPeriod.slideList_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.slideList_succ

/-- info: 'SkewRibbonPeriod.det_jtMatrix_slide_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.det_jtMatrix_slide_succ

/-- info: 'SkewRibbonPeriod.det_jtMatrix_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.det_jtMatrix_slide

/-- info: 'SkewRibbonPeriod.pairCount_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pairCount_comp

/-- info: 'SkewRibbonPeriod.pairCount_slide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pairCount_slide
