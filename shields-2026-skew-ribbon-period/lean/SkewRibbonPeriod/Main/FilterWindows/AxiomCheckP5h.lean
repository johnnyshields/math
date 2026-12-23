/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Main.FilterWindows.QReturn
import SkewRibbonPeriod.Main.FilterWindows.EndResponse
import SkewRibbonPeriod.Main.FilterWindows.Windows
import SkewRibbonPeriod.Main.FilterWindows.Split
import SkewRibbonPeriod.Main.FilterWindows.ComparisonAnti

/-!
# Axiom footprint of the filter windows

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.Response.strict_eq_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.strict_eq_of_height

/-- info: 'SkewRibbonPeriod.qReturn_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.qReturn_strict

/-- info: 'SkewRibbonPeriod.Response.end_filter_of_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_of_response

/-- info: 'SkewRibbonPeriod.Response.end_filter_of_response_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_of_response_upper

/-- info: 'SkewRibbonPeriod.Response.end_filter_of_response_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.end_filter_of_response_lower

/-- info: 'SkewRibbonPeriod.Response.endWindows_of_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.endWindows_of_response

/-- info: 'SkewRibbonPeriod.Response.endWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.endWindows

/-- info: 'SkewRibbonPeriod.ordWindows_of_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordWindows_of_template


/-- info: 'SkewRibbonPeriod.Response.mem_flagI_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.mem_flagI_antitranspose

/-- info: 'SkewRibbonPeriod.Response.mem_flagC_antitranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Response.mem_flagC_antitranspose

/-- info: 'SkewRibbonPeriod.ordWindows_anti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.ordWindows_anti_iff
