/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.FilterMixed.ComplementDual
import SkewRibbonPeriod.Main.FilterMixed.PairFilter
import SkewRibbonPeriod.Main.FilterMixed.FrameFilter
import SkewRibbonPeriod.Main.FilterMixed.MixedEnd
import SkewRibbonPeriod.Main.FilterMixed.MixedCol
import SkewRibbonPeriod.Main.FilterMixed.MixedStates

/-!
# Axiom footprint of the mixed-state window lane

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.dualUpper_upperHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.dualUpper_upperHeight

/-- info: 'SkewRibbonPeriod.Response.CapTemplate.dualUpper_capRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.CapTemplate.dualUpper_capRows

/-- info: 'SkewRibbonPeriod.Response.end_filter_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_one

/-- info: 'SkewRibbonPeriod.Response.end_filter_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_pair

/-- info: 'SkewRibbonPeriod.Response.Frame2.filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.Frame2.filter

/-- info: 'SkewRibbonPeriod.Response.Frame2.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.Frame2.dual

/-- info: 'SkewRibbonPeriod.Response.dual_claim_of_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.dual_claim_of_filter

/-- info: 'SkewRibbonPeriod.mixed_filters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixed_filters

/-- info: 'SkewRibbonPeriod.rowWindows_of_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.rowWindows_of_template

/-- info: 'SkewRibbonPeriod.colWindows_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colWindows_of_frame

/-- info: 'SkewRibbonPeriod.colFrame_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.colFrame_of_lists

/-- info: 'SkewRibbonPeriod.mixedStateWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.mixedStateWindows

