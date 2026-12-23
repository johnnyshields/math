/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.Filter.OrdinaryZero
import SkewRibbonPeriod.Main.Filter.ColumnDual
import SkewRibbonPeriod.Main.Filter.ActualSetup
import SkewRibbonPeriod.Main.Filter.ActualInstance
import SkewRibbonPeriod.Main.Filter.EndAll
import SkewRibbonPeriod.Main.Filter.AnchoredCap
import SkewRibbonPeriod.Main.Filter.AnchoredForcing
import SkewRibbonPeriod.Main.Filter.AnchoredRestrict
import SkewRibbonPeriod.Main.Filter.AnchoredAssembly
import SkewRibbonPeriod.Main.Filter.AnchoredTemplate
import SkewRibbonPeriod.Main.Filter.UpperEnd
import SkewRibbonPeriod.Main.Filter.LowerEnd
import SkewRibbonPeriod.Main.Filter.EndTemplate
import SkewRibbonPeriod.Main.Filter.ResponseEquation
import SkewRibbonPeriod.Main.Filter.HighBridge
import SkewRibbonPeriod.Main.Filter.SourceSolutions
import SkewRibbonPeriod.Main.Filter.ClockAssembly
import SkewRibbonPeriod.Main.Filter.TemplateBridge
import SkewRibbonPeriod.Main.Filter.ResponseFromConstant
import SkewRibbonPeriod.Main.Filter.OrdResponseReduction
import SkewRibbonPeriod.Main.Filter.CapHighScalar

/-!
# Axiom footprint of the cap window filter lane

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.ordinary_zero_of_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordinary_zero_of_line

/-- info: 'SkewRibbonPeriod.Response.end_filter_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_both
/-- info: 'SkewRibbonPeriod.Response.TopData.end_pole_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.end_pole_expansion

/-- info: 'SkewRibbonPeriod.Response.topData_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.topData_of_component
/-- info: 'SkewRibbonPeriod.Response.reflect_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.reflect_component

/-- info: 'SkewRibbonPeriod.Response.upper_topData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.upper_topData

/-- info: 'SkewRibbonPeriod.Response.lower_topData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.lower_topData

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.feas_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.feas_core

/-- info: 'SkewRibbonPeriod.Response.end_filter_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_all

/-- info: 'SkewRibbonPeriod.Response.end_filter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_lt

/-- info: 'SkewRibbonPeriod.Response.end_filter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_eq

/-- info: 'SkewRibbonPeriod.Response.end_filter_one_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_one_end

/-- info: 'SkewRibbonPeriod.Response.TopData.end_pole_expansion'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.end_pole_expansion'

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.feas_capCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.feas_capCore

/-- info: 'SkewRibbonPeriod.Response.capSetup_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.capSetup_det_ne_zero

/-- info: 'SkewRibbonPeriod.Response.anchored_capVector_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.anchored_capVector_limit

/-- info: 'SkewRibbonPeriod.LocalForcing.vacancy_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.vacancy_forcing

/-- info: 'SkewRibbonPeriod.LocalForcing.coreColumn_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.coreColumn_forcing

/-- info: 'SkewRibbonPeriod.LocalForcing.bottom_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.bottom_forcing

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.anchored_vacancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.anchored_vacancy

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.anchored_coreColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.anchored_coreColumn

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.anchored_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.anchored_bottom

/-- info: 'SkewRibbonPeriod.Response.TopData.anchored_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.anchored_forcing

/-- info: 'SkewRibbonPeriod.Response.anchor_of_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.anchor_of_template

/-- info: 'SkewRibbonPeriod.Response.upper_end_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.upper_end_data

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.reflectT_upperHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.reflectT_upperHeight

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.reflectT_activeUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.reflectT_activeUp

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.top_of_heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.top_of_heights

/-- info: 'SkewRibbonPeriod.Response.lower_end_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.lower_end_data

/-- info: 'SkewRibbonPeriod.Response.specEv_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.specEv_iota

/-- info: 'SkewRibbonPeriod.Response.inv_iota_mem_specRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.inv_iota_mem_specRing

/-- info: 'SkewRibbonPeriod.Response.schur_specEv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.schur_specEv

/-- info: 'SkewRibbonPeriod.Contacts.anchorDinv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.anchorDinv_eq

/-- info: 'SkewRibbonPeriod.Contacts.forcingZero_eq_schur_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.forcingZero_eq_schur_labels

/-- info: 'SkewRibbonPeriod.Response.pos_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pos_component

/-- info: 'SkewRibbonPeriod.Response.exists_spec_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.exists_spec_family

/-- info: 'SkewRibbonPeriod.Response.Comp.comp_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.Comp.comp_signs

/-- info: 'SkewRibbonPeriod.Response.TopData.compF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.compF_eq

/-- info: 'SkewRibbonPeriod.Response.TopData.gForce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.gForce_eq

/-- info: 'SkewRibbonPeriod.Response.TopData.pos_of_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.TopData.pos_of_signs

/-- info: 'SkewRibbonPeriod.Response.ends_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ends_positive

/-- info: 'SkewRibbonPeriod.Response.reflectT_top_mem_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.reflectT_top_mem_core

/-- info: 'SkewRibbonPeriod.Response.end_filter_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_template

/-- info: 'SkewRibbonPeriod.Response.phi_coeff_zero_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.phi_coeff_zero_add

/-- info: 'SkewRibbonPeriod.Response.upper_phi_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.upper_phi_small

/-- info: 'SkewRibbonPeriod.Response.nuScale_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nuScale_injective

/-- info: 'SkewRibbonPeriod.Response.nuScaleK_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nuScaleK_iota

/-- info: 'SkewRibbonPeriod.Response.nuS_mul_nuScale_hh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nuS_mul_nuScale_hh

/-- info: 'SkewRibbonPeriod.Response.hall_read_nu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.hall_read_nu_zero

/-- info: 'SkewRibbonPeriod.Response.clock_read_nu_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clock_read_nu_zero

/-- info: 'SkewRibbonPeriod.Response.nu_system_of_phys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nu_system_of_phys

/-- info: 'SkewRibbonPeriod.Response.nu_system_of_phys_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nu_system_of_phys_left

/-- info: 'SkewRibbonPeriod.Response.srcRL_nu_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.srcRL_nu_truncation

/-- info: 'SkewRibbonPeriod.Response.kernel_trivial_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.kernel_trivial_of_card

/-- info: 'SkewRibbonPeriod.Response.srcRL_nu_truncation_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.srcRL_nu_truncation_of_card

/-- info: 'SkewRibbonPeriod.Response.hkerR_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.hkerR_of_card

/-- info: 'SkewRibbonPeriod.Response.hkerL_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.hkerL_of_card

/-- info: 'SkewRibbonPeriod.Response.boolean_state_of_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.boolean_state_of_clock

/-- info: 'SkewRibbonPeriod.Response.complementary_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.complementary_of_high

/-- info: 'SkewRibbonPeriod.Response.clocks_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clocks_assembly

/-- info: 'SkewRibbonPeriod.Response.flagI_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.flagI_eq_image

/-- info: 'SkewRibbonPeriod.Response.flagC_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.flagC_eq_image

/-- info: 'SkewRibbonPeriod.Response.srcDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.srcDet_ne_zero

/-- info: 'SkewRibbonPeriod.Response.leftCapVec_isProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.leftCapVec_isProj

/-- info: 'SkewRibbonPeriod.Response.rightCapVec_isProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.rightCapVec_isProj

/-- info: 'SkewRibbonPeriod.Response.phi_coeff_zero_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.phi_coeff_zero_of_const

/-- info: 'SkewRibbonPeriod.Response.responseEqUpper_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.responseEqUpper_of_const

/-- info: 'SkewRibbonPeriod.Response.responseEq_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.responseEq_of_const

/-- info: 'SkewRibbonPeriod.responseEqLower_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.responseEqLower_of_const
/-- info: 'SkewRibbonPeriod.qReturn_unit_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.qReturn_unit_cap
/-- info: 'SkewRibbonPeriod.qReturn_unit_cap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.qReturn_unit_cap_lower
/-- info: 'SkewRibbonPeriod.ordResponse_of_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordResponse_of_const

/-- info: 'SkewRibbonPeriod.Response.scalarHigh_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.scalarHigh_sum_zero
/-- info: 'SkewRibbonPeriod.Response.constResponseBoth_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.constResponseBoth_of_high
/-- info: 'SkewRibbonPeriod.rowConstResponse_of_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowConstResponse_of_high
