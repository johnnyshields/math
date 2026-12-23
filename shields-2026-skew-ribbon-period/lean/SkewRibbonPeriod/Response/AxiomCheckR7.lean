/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.StairCongruence
import SkewRibbonPeriod.Coincident.Entry.ClockMarked
import SkewRibbonPeriod.Coincident.Entry.ResidueContact
import SkewRibbonPeriod.Coincident.Entry.ClassPole
import SkewRibbonPeriod.Coincident.Entry.CoherentLiteral

/-!
# Axiom guards: the marked clock trace, its caps, and the residue congruences

Pins the axiom footprint of `Entry.ClockMarked`, `Entry.StairCaps`, `Entry.StairCongruence`,
`Entry.ClassPole`, `Entry.ResidueContact` and `Entry.CoherentLiteral` (`lem:coincident-reader`:
the clock trace on the marked block, the highest pole of the clock trace with caps of the class
pole, the residue congruences, their form as graph sums of shifted currents over the residue
field, and the literal edges at a scaled coherent generator).
-/

/-- info: 'SkewRibbonPeriod.PoleOrder.res_row_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_row_rankOne

/-- info: 'SkewRibbonPeriod.PoleOrder.res_col_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_col_rankOne

/-- info: 'SkewRibbonPeriod.PoleOrder.stairBorder_clock_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stairBorder_clock_caps

/-- info: 'SkewRibbonPeriod.PoleOrder.adjugate_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.adjugate_rankOne

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_det

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_adjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_adjugate

/-- info: 'SkewRibbonPeriod.PoleOrder.SimpleRankOne.res_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.SimpleRankOne.res_rankOne

/-- info: 'SkewRibbonPeriod.PoleOrder.stair_edge_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stair_edge_sum

/-- info: 'SkewRibbonPeriod.PoleOrder.stair_clock_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stair_clock_congruence

/-- info: 'SkewRibbonPeriod.PoleOrder.stair_hall_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stair_hall_congruence

/-- info: 'SkewRibbonPeriod.trace_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.trace_submatrix

/-- info: 'SkewRibbonPeriod.toSquareBlockProp_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.toSquareBlockProp_mul_inv

/-- info: 'SkewRibbonPeriod.inv_toSquareBlockProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.inv_toSquareBlockProp

/-- info: 'SkewRibbonPeriod.isUnit_det_toSquareBlockProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.isUnit_det_toSquareBlockProp

/-- info: 'SkewRibbonPeriod.trace_toSquareBlockProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.trace_toSquareBlockProp

/-- info: 'SkewRibbonPeriod.shiftE_zero_of_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.shiftE_zero_of_band

/-- info: 'SkewRibbonPeriod.clock_trace_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.clock_trace_marked

/-- info: 'SkewRibbonPeriod.ClockEquation.marked_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.ClockEquation.marked_trace

/-- info: 'SkewRibbonPeriod.PoleOrder.affine_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.affine_inv

/-- info: 'SkewRibbonPeriod.PoleOrder.isRegAt_aeval_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.isRegAt_aeval_affine

/-- info: 'SkewRibbonPeriod.PoleOrder.resAt_aeval_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.resAt_aeval_affine

/-- info: 'SkewRibbonPeriod.PoleOrder.res_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_pairing

/-- info: 'SkewRibbonPeriod.PoleOrder.res_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_balanced

/-- info: 'SkewRibbonPeriod.PoleOrder.ContactData.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.ContactData.residue

/-- info: 'SkewRibbonPeriod.PoleOrder.pairing_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.pairing_update

/-- info: 'SkewRibbonPeriod.PoleOrder.balanced_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.balanced_update

/-- info: 'SkewRibbonPeriod.PoleOrder.cof_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.cof_reg

/-- info: 'SkewRibbonPeriod.PoleOrder.res_self_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_self_pairing

/-- info: 'SkewRibbonPeriod.PoleOrder.self_kernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.self_kernel_eq

/-- info: 'SkewRibbonPeriod.PoleOrder.res_edge_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_edge_clock

/-- info: 'SkewRibbonPeriod.PoleOrder.res_edge_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.res_edge_hall

/-- info: 'SkewRibbonPeriod.PoleOrder.stair_clock_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stair_clock_shifted

/-- info: 'SkewRibbonPeriod.PoleOrder.stair_hall_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.PoleOrder.stair_hall_shifted

/-- info: 'SkewRibbonPeriod.pairing_superset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pairing_superset

/-- info: 'SkewRibbonPeriod.balanced_superset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.balanced_superset

/-- info: 'SkewRibbonPeriod.pairing_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pairing_smul

/-- info: 'SkewRibbonPeriod.balanced_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.balanced_smul

/-- info: 'SkewRibbonPeriod.Contacts.ContactData.of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ContactData.of_smul

/-- info: 'SkewRibbonPeriod.Contacts.ContactData.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ContactData.update

/-- info: 'SkewRibbonPeriod.graph_literal_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.graph_literal_scaled
