-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass/AxiomCheckA2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CoreClass.Final
import SkewRibbonPeriod.CoreClass.FactorReversal

/-!
# Axiom footprint of the `lem:core-class` closure

Every declaration depends only on the three standard axioms.

Sorry-free.
-/

/-- info: 'SkewRibbonPeriod.diagRows_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.diagRows_cells

/-- info: 'SkewRibbonPeriod.height_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_cells

/-- info: 'SkewRibbonPeriod.height_cells_toProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_cells_toProfile

/-- info: 'SkewRibbonPeriod.height_cells_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_cells_core

/-- info: 'SkewRibbonPeriod.core_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_realized

/-- info: 'SkewRibbonPeriod.core_class_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.core_class_actual

/-- info: 'SkewRibbonPeriod.origin_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.origin_injOn

/-- info: 'SkewRibbonPeriod.card_le_card_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.card_le_card_compose

/-- info: 'SkewRibbonPeriod.terminalRigidity_of_jointAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.terminalRigidity_of_jointAt

/-- info: 'SkewRibbonPeriod.towers_exhaust_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.towers_exhaust_below

/-- info: 'SkewRibbonPeriod.lower_full_with_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.lower_full_with_exhaustion
