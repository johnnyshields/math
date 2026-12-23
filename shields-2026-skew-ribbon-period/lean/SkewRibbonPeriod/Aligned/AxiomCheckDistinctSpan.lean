/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.DistinctSpan
import SkewRibbonPeriod.CoreClass.BetaHeightDiagram
import SkewRibbonPeriod.Contacts.Leading.Unconditional
import SkewRibbonPeriod.Contacts.Leading.SelfLimitFull
import SkewRibbonPeriod.Contacts.Leading.Extension
import SkewRibbonPeriod.Contacts.Leading.RowExtension
import SkewRibbonPeriod.Alternative.Scalar

/-! Axiom guards for the distinct-phase span clause and for the contact family. -/

/-- info: 'SkewRibbonPeriod.distinct_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_realization

/-- info: 'SkewRibbonPeriod.genSpan_cellSchur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.genSpan_cellSchur

/-- info: 'SkewRibbonPeriod.span_of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.span_of_canonical

/-- info: 'SkewRibbonPeriod.distinct_realization_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_realization_span

/-- info: 'SkewRibbonPeriod.height_cells_toProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.height_cells_toProfile

/-- info: 'SkewRibbonPeriod.distinct_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.distinct_leading

/-- info: 'SkewRibbonPeriod.Contacts.contact_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.contact_rigidity

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.contact_graph

/-- info: 'SkewRibbonPeriod.Contacts.directional_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.directional_contact

/-- info: 'SkewRibbonPeriod.Contacts.column_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.column_extension

/-- info: 'SkewRibbonPeriod.Contacts.row_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.row_extension

/-- info: 'SkewRibbonPeriod.Contacts.contact_self_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.contact_self_limit

/-- info: 'SkewRibbonPeriod.Contacts.alt_scalar_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.Contacts.alt_scalar_ordinary
