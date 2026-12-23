-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/AxiomCheckF2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Arithmetic
import SkewRibbonPeriod.Coincident.SeamPolynomial

/-!
# Axiom guards for the coincident-phase arithmetic

Pins the axiom footprint of every theorem of `SkewRibbonPeriod.Coincident.Arithmetic` and
`SkewRibbonPeriod.Coincident.SeamPolynomial`.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.offsets_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.offsets_zero

/-- info: 'SkewRibbonPeriod.width_after_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_after_strip

/-- info: 'SkewRibbonPeriod.width_ge_after_strip' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_ge_after_strip

/-- info: 'SkewRibbonPeriod.charge_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.charge_abs

/-- info: 'SkewRibbonPeriod.residue_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.residue_trichotomy

/-- info: 'SkewRibbonPeriod.coincident_widths_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coincident_widths_eq

/-- info: 'SkewRibbonPeriod.two_coincident_span' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.two_coincident_span

/-- info: 'SkewRibbonPeriod.seam_counts_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_counts_zero

/-- info: 'SkewRibbonPeriod.one_coincident_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.one_coincident_width

/-- info: 'SkewRibbonPeriod.wide_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wide_phase

/-- info: 'SkewRibbonPeriod.range_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.range_two

/-- info: 'SkewRibbonPeriod.range_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.range_one

/-- info: 'SkewRibbonPeriod.wide_clock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.wide_clock

/-- info: 'SkewRibbonPeriod.pole_paths_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pole_paths_count

/-- info: 'SkewRibbonPeriod.path_short_edges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.path_short_edges

/-- info: 'SkewRibbonPeriod.finer_score_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.finer_score_lt

/-- info: 'SkewRibbonPeriod.slot_word_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.slot_word_constant

/-- info: 'SkewRibbonPeriod.lead_edge_pos_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lead_edge_pos_clock

/-- info: 'SkewRibbonPeriod.lead_sum_neg_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lead_sum_neg_clock

/-- info: 'SkewRibbonPeriod.runLens_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.runLens_length

/-- info: 'SkewRibbonPeriod.weight_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.weight_single_one

/-- info: 'SkewRibbonPeriod.cutMonomial_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cutMonomial_inr

/-- info: 'SkewRibbonPeriod.cutMonomial_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cutMonomial_injOn

/-- info: 'SkewRibbonPeriod.coeff_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.coeff_seam

/-- info: 'SkewRibbonPeriod.seam_degree_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_degree_balance

/-- info: 'SkewRibbonPeriod.monomial_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.monomial_cut

/-- info: 'SkewRibbonPeriod.seam_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.seam_specialize

/-- info: 'SkewRibbonPeriod.runsAux_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.runsAux_length

