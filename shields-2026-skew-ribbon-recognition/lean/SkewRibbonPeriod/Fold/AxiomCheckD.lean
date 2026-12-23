-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/AxiomCheckD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Fold.FoldChart
import SkewRibbonPeriod.Aligned.EqualWidth

/-!
# Exact axiom footprint guards for the fold modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cycles

/-- info: 'SkewRibbonPeriod.cycles_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cycles_antitone

/-- info: 'SkewRibbonPeriod.cycles_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cycles_monotone

/-- info: 'SkewRibbonPeriod.gPeriodicOn_of_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.gPeriodicOn_of_cycles

/-- info: 'SkewRibbonPeriod.cycle_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cycle_budget

/-- info: 'SkewRibbonPeriod.exists_generic_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_generic_bits

/-- info: 'SkewRibbonPeriod.isLineOuter_of_const_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLineOuter_of_const_bits

/-- info: 'SkewRibbonPeriod.isLineOuter_of_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.isLineOuter_of_ports

/-- info: 'SkewRibbonPeriod.exists_generic_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.exists_generic_words

/-- info: 'SkewRibbonPeriod.fold_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_a

/-- info: 'SkewRibbonPeriod.fold_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_b

/-- info: 'SkewRibbonPeriod.fold_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_c

/-- info: 'SkewRibbonPeriod.fold_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_d

/-- info: 'SkewRibbonPeriod.width_of_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.width_of_period

/-- info: 'SkewRibbonPeriod.fold_score_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_score_lt

/-- info: 'SkewRibbonPeriod.fold_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.fold_chart

/-- info: 'SkewRibbonPeriod.chart_score_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.chart_score_lt

/-- info: 'SkewRibbonPeriod.source_minimal_period_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.source_minimal_period_contradiction

/-- info: 'SkewRibbonPeriod.equal_width_of_span_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.equal_width_of_span_law
