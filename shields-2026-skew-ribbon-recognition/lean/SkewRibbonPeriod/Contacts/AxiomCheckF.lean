-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/AxiomCheckF.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/

import SkewRibbonPeriod.Contacts.Lagrange
import SkewRibbonPeriod.Contacts.Rigidity
import SkewRibbonPeriod.Contacts.ContactRigidity
import SkewRibbonPeriod.Contacts.ContactGraph
import SkewRibbonPeriod.Contacts.Directional
import SkewRibbonPeriod.Contacts.Extension
import SkewRibbonPeriod.Contacts.WeakSign
import SkewRibbonPeriod.Contacts.LabelSystem

/-!
# Exact axiom footprint guards for the contact modules

Each guarded declaration depends on exactly the listed axioms.
-/

/-- info: 'SkewRibbonPeriod.Contacts.pairing_sub_self_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.pairing_sub_self_E

/-- info: 'SkewRibbonPeriod.Contacts.pairing_sub_self_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.pairing_sub_self_F

/-- info: 'SkewRibbonPeriod.Contacts.balanced_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.balanced_eq_sum

/-- info: 'SkewRibbonPeriod.Contacts.balanced_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.balanced_eq

/-- info: 'SkewRibbonPeriod.Contacts.HasLead.coeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.HasLead.coeff_mul

/-- info: 'SkewRibbonPeriod.Contacts.coeff_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.coeff_current

/-- info: 'SkewRibbonPeriod.Contacts.two_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.two_sum_eq_zero

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.balanced_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.balanced_eq_zero_iff

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.crossK_eq_fE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.crossK_eq_fE_iff

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.crossK_eq_fF_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.crossK_eq_fF_iff

/-- info: 'SkewRibbonPeriod.Contacts.RigidSetup.reverse_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.RigidSetup.reverse_eq_zero_iff

/-- info: 'SkewRibbonPeriod.Contacts.sum_current_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.sum_current_eq_zero

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_graph_balanced

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph_inclusion_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_graph_inclusion_E

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph_inclusion_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_graph_inclusion_F

/-- info: 'SkewRibbonPeriod.Contacts.contact_graph_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.contact_graph_reverse

/-- info: 'SkewRibbonPeriod.Contacts.DirectionalSetup.balanced_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.DirectionalSetup.balanced_eq_zero_iff

/-- info: 'SkewRibbonPeriod.Contacts.ExtensionSetup.contraction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ExtensionSetup.contraction_eq

/-- info: 'SkewRibbonPeriod.Contacts.ExtensionSetup.contraction_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.ExtensionSetup.contraction_eq_zero_iff

/-- info: 'SkewRibbonPeriod.Contacts.board_det_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.board_det_split

/-- info: 'SkewRibbonPeriod.Contacts.natDegree_det_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.natDegree_det_le

/-- info: 'SkewRibbonPeriod.Contacts.negLexExp_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.negLexExp_split

/-- info: 'SkewRibbonPeriod.Contacts.negLexExp_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.negLexExp_connected

/-- info: 'SkewRibbonPeriod.Contacts.weak_sign_leadingCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.weak_sign_leadingCoeff

/-- info: 'SkewRibbonPeriod.Contacts.eventually_pos_of_leadingCoeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.eventually_pos_of_leadingCoeff_pos

/-- info: 'SkewRibbonPeriod.Contacts.weak_sign_simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.weak_sign_simultaneous

/-- info: 'SkewRibbonPeriod.Contacts.reduced_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.reduced_equation

/-- info: 'SkewRibbonPeriod.Contacts.nonanchor_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.nonanchor_series

/-- info: 'SkewRibbonPeriod.Contacts.absent_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.absent_residual

/-- info: 'SkewRibbonPeriod.Contacts.system_leading_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.system_leading_one

/-- info: 'SkewRibbonPeriod.Contacts.system_leading_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.system_leading_zero

/-- info: 'SkewRibbonPeriod.Contacts.label_leading_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.label_leading_one

/-- info: 'SkewRibbonPeriod.Contacts.label_leading_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.label_leading_zero

/-- info: 'SkewRibbonPeriod.Contacts.hasLead_of_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonPeriod.Contacts.hasLead_of_series
