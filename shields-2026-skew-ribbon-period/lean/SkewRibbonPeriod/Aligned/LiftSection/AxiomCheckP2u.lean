/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PaperTransportWindows

/-!
# Axiom guard for the end windows against a transport of the fine inner

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.paper_fiber_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.paper_fiber_windows

/-- info: 'SkewRibbonPeriod.paper_parent_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.paper_parent_window

/-- info: 'SkewRibbonPeriod.paper_window_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.paper_window_profile

/-- info: 'SkewRibbonPeriod.paper_endWindowsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.paper_endWindowsT
