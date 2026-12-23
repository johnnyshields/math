/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Poles.EndFilter.TopFilter
import SkewRibbonPeriod.Coincident.Entry.PathSum
import SkewRibbonPeriod.Coincident.Entry.LongEdge

/-!
# Axiom guards: the end filter on the cap setup, the band-path clock trace

Pins the axiom footprint of `EndFilter.TopSupport` and `EndFilter.TopFilter` (`thm:end-filter`
with `eq:end-pole-expansion` derived from `lem:first-response` and the triangular support of
`A₀⁻¹ e_c`), and of `Entry.PathSum` and `Entry.LongEdge` (`lem:coincident-reader`, the band-path
expansion of the clock trace and the long-edge contraction).
-/

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.inv_top_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.inv_top_support

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.yinv_top_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.yinv_top_projection

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero_top

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.phiSum_coeff_zero_end

/-- info: 'SkewRibbonPeriod.Response.transc_two_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.transc_two_poles

/-- info: 'SkewRibbonPeriod.Response.end_filter_transc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.end_filter_transc

/-- info: 'SkewRibbonPeriod.Response.end_filter_transc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.end_filter_transc_one

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.end_filter_top_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.end_filter_top_one

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.end_filter_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.end_filter_top

/-- info: 'SkewRibbonPeriod.Response.transcendental_hK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.transcendental_hK

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.end_filter_top_one_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.end_filter_top_one_lower

/-- info: 'SkewRibbonPeriod.bordered_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.bordered_inv

/-- info: 'SkewRibbonPeriod.bordered_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.bordered_trace

/-- info: 'SkewRibbonPeriod.stairInvBlock_rankOne_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.stairInvBlock_rankOne_gt

/-- info: 'SkewRibbonPeriod.portTV_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.portTV_adjacent

/-- info: 'SkewRibbonPeriod.stair_path_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.stair_path_sum

/-- info: 'SkewRibbonPeriod.trace_stair_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.trace_stair_strict

/-- info: 'SkewRibbonPeriod.endVec_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.endVec_lt

/-- info: 'SkewRibbonPeriod.startVec_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.startVec_pos

/-- info: 'SkewRibbonPeriod.stairBorder_clock_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.stairBorder_clock_trace

/-- info: 'SkewRibbonPeriod.Contacts.self_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.self_pairing

/-- info: 'SkewRibbonPeriod.Contacts.block_contactData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.block_contactData

/-- info: 'SkewRibbonPeriod.Contacts.edge_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.edge_clock

/-- info: 'SkewRibbonPeriod.Contacts.edge_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.edge_hall
