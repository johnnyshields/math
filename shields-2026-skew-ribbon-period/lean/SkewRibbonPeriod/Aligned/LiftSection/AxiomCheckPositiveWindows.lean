/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowsTransport

/-!
# Axiom guard for the positive end windows

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.positive_window_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positive_window_compose

/-- info: 'SkewRibbonPeriod.positive_fiber_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positive_fiber_windows

/-- info: 'SkewRibbonPeriod.positive_endWindowsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.positive_endWindowsT
