/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.WindowOrientTransfer

/-!
# Axiom check: matched end windows read on the inners of the marks

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.first_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.first_window_iff

/-- info: 'SkewRibbonPeriod.innerWindows_of_endWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.innerWindows_of_endWindow

/-- info: 'SkewRibbonPeriod.innerWindows_of_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.innerWindows_of_matched
