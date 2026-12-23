/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.ClockTop
import SkewRibbonPeriod.Poles.EndFilter.Filter
import SkewRibbonPeriod.Response.Reflect
import SkewRibbonPeriod.Response.WeightedCore
import SkewRibbonPeriod.Response.CapDuality
import SkewRibbonPeriod.Poles.CapLedger
import SkewRibbonPeriod.Poles.ScalarSign
import SkewRibbonPeriod.Response.ObserverZero
import SkewRibbonPeriod.Coincident.Entry.ClockNormalized

/-!
# Axiom guards: clock bridges, end filter, cap ledger, lower limits, cap duality

Pins the axiom footprint of `ClockTop` and `ClockNormalized` (`lem:coincident-reader`),
`ObserverZero` (`eq:whole-observers`), `EndFilter.Filter` and the top-row projection
(`thm:end-filter`, `eq:local-pole-data`), `CapLedger` and `ScalarSign` (`tab:cap-signs`,
`thm:scalar-synchronization`), the lower absent Boolean limit and the core-column weighted limit
(`lem:boolean`), and `CapDuality` (`eq:cap-duality`, `eq:paired-current`).
-/

/-- info: 'SkewRibbonPeriod.ClockEquation.top_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.top_det

/-- info: 'SkewRibbonPeriod.topClock_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.topClock_cofactor

/-- info: 'SkewRibbonPeriod.ClockEquation.top_cofactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.top_cofactor

/-- info: 'SkewRibbonPeriod.map_inv_ringHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.map_inv_ringHom

/-- info: 'SkewRibbonPeriod.localFD_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.localFD_rat

/-- info: 'SkewRibbonPeriod.endSummand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.endSummand_eq

/-- info: 'SkewRibbonPeriod.sum_endSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.sum_endSummand

/-- info: 'SkewRibbonPeriod.endSummand_of_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.endSummand_of_forcing

/-- info: 'SkewRibbonPeriod.capForcing_vacancy_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.capForcing_vacancy_rat

/-- info: 'SkewRibbonPeriod.capForcing_bottom_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.capForcing_bottom_rat

/-- info: 'SkewRibbonPeriod.capForcing_coreColumn_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.capForcing_coreColumn_rat

/-- info: 'SkewRibbonPeriod.lowerForcing_vacancy_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.lowerForcing_vacancy_rat

/-- info: 'SkewRibbonPeriod.lowerForcing_coreRow_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.lowerForcing_coreRow_rat

/-- info: 'SkewRibbonPeriod.end_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.end_filter

/-- info: 'SkewRibbonPeriod.end_filter_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.end_filter_one

/-- info: 'SkewRibbonPeriod.evalHn_clockEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.evalHn_clockEntry

/-- info: 'SkewRibbonPeriod.cof_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.cof_map

/-- info: 'SkewRibbonPeriod.ClockEquation.top_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.top_trace

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.lower_boolean_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.lower_boolean_absent

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.weightedResidual_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.weightedResidual_limit

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.sum_topLim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.sum_topLim

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_weighted_limit_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_weighted_limit_core

/-- info: 'SkewRibbonPeriod.Response.read_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.read_pairing

/-- info: 'SkewRibbonPeriod.Response.read_theta_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.read_theta_pairing

/-- info: 'SkewRibbonPeriod.Response.read_self_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.read_self_complement

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.sigma_not_I₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.sigma_not_I₀

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.tau_not_C₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.tau_not_C₀

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.upper_cap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.upper_cap_pair

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lower_cap_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lower_cap_pair

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.upper_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.upper_ledger

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.lower_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.lower_ledger

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.ledger_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.CapTemplate.ledger_states

/-- info: 'SkewRibbonPeriod.Response.missing_upper_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.missing_upper_sign

/-- info: 'SkewRibbonPeriod.Response.missing_lower_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.missing_lower_sign

/-- info: 'SkewRibbonPeriod.Response.added_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.added_sign

/-- info: 'SkewRibbonPeriod.Response.ordinary_shift_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ordinary_shift_vanish

/-- info: 'SkewRibbonPeriod.Response.weight_zero_of_ev_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.weight_zero_of_ev_ne

/-- info: 'SkewRibbonPeriod.Response.row_hall_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.row_hall_vanish

/-- info: 'SkewRibbonPeriod.Response.col_hall_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.col_hall_vanish

/-- info: 'SkewRibbonPeriod.Response.commutator_pderiv_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.commutator_pderiv_hall

/-- info: 'SkewRibbonPeriod.Response.commutator_pderiv_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.commutator_pderiv_clock

/-- info: 'SkewRibbonPeriod.Response.kappa_eq_zero_of_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.kappa_eq_zero_of_commutator

/-- info: 'SkewRibbonPeriod.Response.fracDer_srcF_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.fracDer_srcF_eq_zero

/-- info: 'SkewRibbonPeriod.Response.hall_srcF_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.hall_srcF_eq_zero

/-- info: 'SkewRibbonPeriod.Response.clock_srcF_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.clock_srcF_eq_zero

/-- info: 'SkewRibbonPeriod.ClockEquation.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.normalized

/-- info: 'SkewRibbonPeriod.LocalForcing.top_row_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.top_row_projection

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero
