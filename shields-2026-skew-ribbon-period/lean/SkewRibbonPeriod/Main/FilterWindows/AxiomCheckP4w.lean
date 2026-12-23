/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.FilterWindows.Assemble
import SkewRibbonPeriod.Main.FilterWindows.ReturnEquations
import SkewRibbonPeriod.Main.FilterWindows.CapTruncation
import SkewRibbonPeriod.Main.FilterWindows.ObserverTail
import SkewRibbonPeriod.Main.FilterWindows.HighEquations
import SkewRibbonPeriod.Main.FilterWindows.ReturnDerivatives
import SkewRibbonPeriod.Main.FilterWindows.BlockSolve
import SkewRibbonPeriod.Main.FilterWindows.CapHigh
import SkewRibbonPeriod.Main.FilterWindows.CapHighNu
import SkewRibbonPeriod.Main.FilterWindows.CoreBridge
import SkewRibbonPeriod.Main.FilterWindows.PinCards
import SkewRibbonPeriod.Main.FilterWindows.CapCtxHigh
import SkewRibbonPeriod.Main.FilterWindows.ScalarSum

/-- info: 'SkewRibbonPeriod.clockIdentity_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.clockIdentity_of_limit

/-- info: 'SkewRibbonPeriod.booleanQState_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.booleanQState_of_limit

/-- info: 'SkewRibbonPeriod.capWindowFilter_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capWindowFilter_of_limit

/-- info: 'SkewRibbonPeriod.capWindowFilter_of_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.capWindowFilter_of_clocks

/-- info: 'SkewRibbonPeriod.Response.readH_rightBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readH_rightBase

/-- info: 'SkewRibbonPeriod.Response.readH_leftBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readH_leftBase

/-- info: 'SkewRibbonPeriod.Response.return_right_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.return_right_system

/-- info: 'SkewRibbonPeriod.Response.return_left_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.return_left_system

/-- info: 'SkewRibbonPeriod.Response.readH_X_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readH_X_pow_mul

/-- info: 'SkewRibbonPeriod.Response.readH_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readH_cross

/-- info: 'SkewRibbonPeriod.Response.srcU_base_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.srcU_base_pderiv

/-- info: 'SkewRibbonPeriod.Response.srcV_base_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.srcV_base_pderiv

/-- info: 'SkewRibbonPeriod.Response.pderiv_readH_rightBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_readH_rightBase

/-- info: 'SkewRibbonPeriod.Response.pderiv_readH_leftBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_readH_leftBase

/-- info: 'SkewRibbonPeriod.Response.obsRead_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.obsRead_cross

/-- info: 'SkewRibbonPeriod.Response.obsRead_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.obsRead_eq_sum

/-- info: 'SkewRibbonPeriod.Response.obsRead_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.obsRead_congr

/-- info: 'SkewRibbonPeriod.Response.observer_tail_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.observer_tail_decomposition

/-- info: 'SkewRibbonPeriod.Response.obsRead_clock_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.obsRead_clock_zero

/-- info: 'SkewRibbonPeriod.Response.rightBase_dfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.rightBase_dfree

/-- info: 'SkewRibbonPeriod.Response.leftBase_dfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.leftBase_dfree

/-- info: 'SkewRibbonPeriod.Response.pderiv_obsRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_obsRead

/-- info: 'SkewRibbonPeriod.Response.high_equation_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.high_equation_of_zero

/-- info: 'SkewRibbonPeriod.Response.high_equation_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.high_equation_explicit

/-- info: 'SkewRibbonPeriod.Response.pderiv_return_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_return_right

/-- info: 'SkewRibbonPeriod.Response.pderiv_return_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.pderiv_return_left

/-- info: 'SkewRibbonPeriod.Response.returnR_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.returnR_solve

/-- info: 'SkewRibbonPeriod.Response.returnL_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.returnL_solve

/-- info: 'SkewRibbonPeriod.Response.cap_high_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high_sum

/-- info: 'SkewRibbonPeriod.Response.cap_high_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high_poly

/-- info: 'SkewRibbonPeriod.Response.cap_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high

/-- info: 'SkewRibbonPeriod.Response.nuScaleK_obsRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.nuScaleK_obsRead

/-- info: 'SkewRibbonPeriod.Response.obsReadNu_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.obsReadNu_eq_zero_iff

/-- info: 'SkewRibbonPeriod.Response.cap_high_nu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high_nu

/-- info: 'SkewRibbonPeriod.Response.cap_high_nu_of_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high_nu_of_clock

/-- info: 'SkewRibbonPeriod.Response.readGen_leftBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readGen_leftBase

/-- info: 'SkewRibbonPeriod.Response.readGen_rightBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.readGen_rightBase

/-- info: 'SkewRibbonPeriod.Response.capResidual_leftCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.capResidual_leftCap

/-- info: 'SkewRibbonPeriod.Response.capResidual_rightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.capResidual_rightCap

/-- info: 'SkewRibbonPeriod.Response.xiU_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.xiU_system

/-- info: 'SkewRibbonPeriod.Response.etaU_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.etaU_system

/-- info: 'SkewRibbonPeriod.Response.numer_coeff_xiU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.numer_coeff_xiU

/-- info: 'SkewRibbonPeriod.Response.numer_coeff_etaU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.numer_coeff_etaU

/-- info: 'SkewRibbonPeriod.Response.upper_core_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.upper_core_bridge

/-- info: 'SkewRibbonPeriod.Response.lower_core_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.lower_core_bridge

/-- info: 'SkewRibbonPeriod.Response.cap_high_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.cap_high_split

/-- info: 'SkewRibbonPeriod.Response.prefix_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.prefix_card_eq

/-- info: 'SkewRibbonPeriod.Response.horizon_cards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.horizon_cards

/-- info: 'SkewRibbonPeriod.cap_high_nu_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cap_high_nu_ctx

/-- info: 'SkewRibbonPeriod.Response.scalarHigh_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.scalarHigh_iff

/-- info: 'SkewRibbonPeriod.Response.sum_zero_of_horizon_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.sum_zero_of_horizon_pair

/-- info: 'SkewRibbonPeriod.Response.clockDer_sum_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clockDer_sum_horizon
