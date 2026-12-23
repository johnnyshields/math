/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveRowsIncrement

/-!
# Axiom footprint guard for the row count of the row probes

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.rowComposite_numRows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowComposite_numRows_eq

/-- info: 'SkewRibbonPeriod.positiveRowIncrement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positiveRowIncrement

/-- info: 'SkewRibbonPeriod.positiveRowIncrement_eq_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positiveRowIncrement_eq_second
