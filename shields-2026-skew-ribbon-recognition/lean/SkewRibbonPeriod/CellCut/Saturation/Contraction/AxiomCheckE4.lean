-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/AxiomCheckE4.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CellCut.Saturation.Contraction.Contract
import SkewRibbonPeriod.CellCut.Saturation.Contraction.CreationGates
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild
import SkewRibbonPeriod.CellCut.Saturation.Contraction.RibbonCoarsening
import SkewRibbonPeriod.CellCut.Saturation.Contraction.ShavedCut
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitDeletion
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitLaplace

/-- info: 'SkewRibbonPeriod.psi_weightDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_weightDer

/-- info: 'SkewRibbonPeriod.psi_hallDer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_hallDer

/-- info: 'SkewRibbonPeriod.creation_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.creation_gates

/-- info: 'SkewRibbonPeriod.pderiv_ribbonDet_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.pderiv_ribbonDet_eq_zero_iff

/-- info: 'SkewRibbonPeriod.cost_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.cost_least

/-- info: 'SkewRibbonPeriod.det_unit_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.det_unit_rows

/-- info: 'SkewRibbonPeriod.psi_boardQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_boardQ

/-- info: 'SkewRibbonPeriod.psi_boardQ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_boardQ_eq_zero

/-- info: 'SkewRibbonPeriod.psi_boardQ_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_boardQ_minimum

/-- info: 'SkewRibbonPeriod.unitSign_subdiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.unitSign_subdiagonal

/-- info: 'SkewRibbonPeriod.psi_boardQ_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_boardQ_child

/-- info: 'SkewRibbonPeriod.childRibbon_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.childRibbon_strictMono

/-- info: 'SkewRibbonPeriod.psi_boardQ_childRibbon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.psi_boardQ_childRibbon

/-- info: 'SkewRibbonPeriod.physCut_shaved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.physCut_shaved
