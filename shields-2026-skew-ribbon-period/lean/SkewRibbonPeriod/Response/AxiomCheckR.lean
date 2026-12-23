/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.LiteralEdges
import SkewRibbonPeriod.Response.Boolean
import SkewRibbonPeriod.Response.ClockAlgebra
import SkewRibbonPeriod.Poles.EndFilter.LocalForcing
import SkewRibbonPeriod.Poles.EndFilter.CapLink

/-!
# Axiom guards for the Boolean limit, the clock algebra, the local forcing and the literal edges

Pins the axiom footprint of every theorem of `SkewRibbonPeriod.Response.Boolean`,
`SkewRibbonPeriod.Response.ClockAlgebra`, `SkewRibbonPeriod.Poles.EndFilter.LocalForcing` and
`SkewRibbonPeriod.Coincident.Entry.LiteralEdges`.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.literal_mark_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.literal_mark_slots

/-- info: 'SkewRibbonPeriod.eq_of_sdiff_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.eq_of_sdiff_empty

/-- info: 'SkewRibbonPeriod.empty_of_sum_pos_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.empty_of_sum_pos_zero

/-- info: 'SkewRibbonPeriod.each_zero_of_sum_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.each_zero_of_sum_nonpos

/-- info: 'SkewRibbonPeriod.positive_clock_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positive_clock_literal

/-- info: 'SkewRibbonPeriod.negative_clock_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.negative_clock_literal

/-- info: 'SkewRibbonPeriod.hall_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.hall_literal

/-- info: 'SkewRibbonPeriod.literal_slots_of_graph_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.literal_slots_of_graph_sum

/-- info: 'SkewRibbonPeriod.Response.Tends.ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.Tends.ne_zero

/-- info: 'SkewRibbonPeriod.coface_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coface_clock

/-- info: 'SkewRibbonPeriod.LocalForcing.transpose_inv_mulVec_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.transpose_inv_mulVec_dot

/-- info: 'SkewRibbonPeriod.LocalForcing.capVec_annihilates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.capVec_annihilates

/-- info: 'SkewRibbonPeriod.LocalForcing.capVec_eq_of_annihilates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.capVec_eq_of_annihilates

/-- info: 'SkewRibbonPeriod.LocalForcing.capForcing_vacancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.capForcing_vacancy

/-- info: 'SkewRibbonPeriod.LocalForcing.capForcing_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.capForcing_bottom

/-- info: 'SkewRibbonPeriod.LocalForcing.endpoint_summand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.LocalForcing.endpoint_summand

/-- info: 'SkewRibbonPeriod.Response.small_nuS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.small_nuS

/-- info: 'SkewRibbonPeriod.Response.zeroth_order_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.zeroth_order_quotient

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.proj_zeroth_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.proj_zeroth_order

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.fullResidual_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.fullResidual_of_ne

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.fullResidual_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.fullResidual_self

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_boolean_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_boolean_absent

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.phiSum_top_eq_capLInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.phiSum_top_eq_capLInf

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_boolean_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_boolean_present

/-- info: 'SkewRibbonPeriod.Response.clock_infinity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clock_infinity

/-- info: 'SkewRibbonPeriod.Response.hall_ordinary_exclusive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.hall_ordinary_exclusive

/-- info: 'SkewRibbonPeriod.Response.sum_horizon_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.sum_horizon_clock

/-- info: 'SkewRibbonPeriod.Response.clocks_common_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.clocks_common_sign

/-- info: 'SkewRibbonPeriod.Response.mixed_ordinary_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.mixed_ordinary_hall

/-- info: 'SkewRibbonPeriod.LocalForcing.single_transpose_inv_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.single_transpose_inv_dot

/-- info: 'SkewRibbonPeriod.LocalForcing.coreColCap_annihilates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.coreColCap_annihilates

/-- info: 'SkewRibbonPeriod.LocalForcing.coreColCap_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.coreColCap_unique

/-- info: 'SkewRibbonPeriod.LocalForcing.capForcing_coreColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.capForcing_coreColumn

/-- info: 'SkewRibbonPeriod.LocalForcing.localFD_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.localFD_transpose

/-- info: 'SkewRibbonPeriod.LocalForcing.lowerForcing_coreRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.LocalForcing.lowerForcing_coreRow

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capG_eq_localG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capG_eq_localG
