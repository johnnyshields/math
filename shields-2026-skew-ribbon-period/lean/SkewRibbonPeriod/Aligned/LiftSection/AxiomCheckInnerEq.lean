/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.InnerEqWindows

/-!
# Axiom check for the inner window identification

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.window_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.window_card

/-- info: 'SkewRibbonPeriod.innerWindows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.innerWindows_iff

/-- info: 'SkewRibbonPeriod.inner_windows_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.inner_windows_eq

