-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/AxiomCheckA3c.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.Conormal.MarkSystem
import SkewRibbonPeriod.Aligned.Conormal.Residue

/-!
# Exact axiom footprint guards for the conormal machinery

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.aCoef_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.aCoef_eq

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_add

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_mul

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.compensator_kills_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.compensator_kills_pivot

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.gradK_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.gradK_later

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.compensator_kills_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.compensator_kills_below

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.aCoef_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.aCoef_eq_zero_of_lt

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.Dlt_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.Dlt_flat

/-- info: 'SkewRibbonPeriod.Response.PivotSystem.pderiv_last_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Response.PivotSystem.pderiv_last_band

/-- info: 'SkewRibbonPeriod.pivotSystemOfMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pivotSystemOfMark

/-- info: 'SkewRibbonPeriod.pivotSystemOfMark_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.pivotSystemOfMark_y

/-- info: 'SkewRibbonPeriod.residueNumerator_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.residueNumerator_ne_zero
