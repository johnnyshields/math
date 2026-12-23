/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Entry.ShiftedGraph
import SkewRibbonPeriod.Poles.EndFilter.Residue
import SkewRibbonPeriod.Response.GammaFunctional
import SkewRibbonPeriod.Response.WeightedLimit
import SkewRibbonPeriod.Response.Reflect

/-!
# Axiom guards for the shifted graph sums, the residue step, the cap functional and the weighted and
lower cap limits

Pins the axiom footprint of every theorem of `SkewRibbonPeriod.Coincident.Entry.ShiftedGraph`,
`SkewRibbonPeriod.Poles.EndFilter.Residue`, `SkewRibbonPeriod.Response.GammaFunctional`,
`SkewRibbonPeriod.Response.WeightedLimit` and `SkewRibbonPeriod.Response.Reflect`.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.shifted_graph_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.shifted_graph_literal

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.current_of_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.current_of_shifted

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.coeff_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.coeff_shifted

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.coeff_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.coeff_hall

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.balance_of_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.balance_of_self

/-- info: 'SkewRibbonPeriod.eq_zero_of_affine_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.eq_zero_of_affine_dvd

/-- info: 'SkewRibbonPeriod.residue_two_poles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.residue_two_poles

/-- info: 'SkewRibbonPeriod.residue_one_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.residue_one_pole

/-- info: 'SkewRibbonPeriod.empty_of_ev_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.empty_of_ev_sum

/-- info: 'SkewRibbonPeriod.end_filter_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.end_filter_residue

/-- info: 'SkewRibbonPeriod.end_filter_residue_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.end_filter_residue_one

/-- info: 'SkewRibbonPeriod.Response.trunc_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.trunc_read

/-- info: 'SkewRibbonPeriod.Response.trunc_gamma_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.trunc_gamma_mul

/-- info: 'SkewRibbonPeriod.Response.trunc_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.trunc_D

/-- info: 'SkewRibbonPeriod.Response.pairing_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.pairing_split

/-- info: 'SkewRibbonPeriod.Response.gamma_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.gamma_functional

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.proj_core_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.proj_core_limit

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.intCast_mul_hnu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.intCast_mul_hnu

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capG_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capG_eq_zero

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.upper_weighted_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.upper_weighted_limit

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.refl_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.refl_apply

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.refl_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.refl_refl

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.mem_map_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.mem_map_refl

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.reflect_A_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.reflect_A_submatrix

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.det_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.det_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.reflect_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.reflect_rows

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.reflect_cols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.reflect_cols

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.isColProj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.isColProj_iff

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.fullResidual_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.fullResidual_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.numer_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.numer_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capL_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capL_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.capRhs_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.capRhs_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.lower_boolean_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.lower_boolean_present

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.weightedResidual_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.weightedResidual_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.weightedLim_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.weightedLim_reflect

/-- info: 'SkewRibbonPeriod.Response.ProjSetup.lower_weighted_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.ProjSetup.lower_weighted_limit
