-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/AxiomCheckE2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.StripPeriodic
import SkewRibbonPeriod.CellCut.Saturation.Coarsening

/-!
# Axiom footprint guards for the strip-periodicity reduction
-/

/-- info: 'SkewRibbonPeriod.remainder_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.remainder_of_periodic

/-- info: 'SkewRibbonPeriod.stripJump_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.stripJump_eq_zero

/-- info: 'SkewRibbonPeriod.sum_stripJump_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.sum_stripJump_eq_zero

/-- info: 'SkewRibbonPeriod.leadDet_eq_sum_partitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.leadDet_eq_sum_partitions

/-- info: 'SkewRibbonPeriod.boardDet_eq_sum_partitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.boardDet_eq_sum_partitions
