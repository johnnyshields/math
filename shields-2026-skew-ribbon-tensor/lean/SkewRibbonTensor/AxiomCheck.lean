/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Assembly
import SkewRibbonTensor.CertificateTheorems
import SkewRibbonTensor.Examples
import SkewRibbonTensor.LocalTarget
import SkewRibbonTensor.FirstColumn.Prefix

/-! Guards the axiom footprints of the recognition, factorization, and certificate results. -/

/-- info: 'SkewRibbonTensor.tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.tournament

/-- info: 'SkewRibbonTensor.exists_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.exists_profile

/-- info: 'SkewRibbonTensor.exists_triple_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.exists_triple_choice

/-- info: 'SkewRibbonTensor.coeff_pinnedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.coeff_pinnedMatrix

/-- info: 'SkewRibbonTensor.pinnedMatrix_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.pinnedMatrix_eq_zero_iff

/-- info: 'SkewRibbonTensor.prop_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.prop_cutoff

/-- info: 'SkewRibbonTensor.lem_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.lem_joins

/-- info: 'SkewRibbonTensor.cor_first_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.cor_first_change

/-- info: 'SkewRibbonTensor.common_inner_of_no_supported_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.common_inner_of_no_supported_change

/-- info: 'SkewRibbonTensor.lem_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.lem_births

/-- info: 'SkewRibbonTensor.basis_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.basis_selector

/-- info: 'SkewRibbonTensor.PinnedSelection.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.PinnedSelection.card_le

/-- info: 'SkewRibbonTensor.lem_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.lem_mixed

/-- info: 'SkewRibbonTensor.prop_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.prop_diagonal

/-- info: 'SkewRibbonTensor.thm_pinned_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_pinned_test

/-- info: 'SkewRibbonTensor.cor_common_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.cor_common_inner

/-- info: 'SkewRibbonTensor.thm_classification_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_classification_iff

/-- info: 'SkewRibbonTensor.thm_classification_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_classification_card

/-- info: 'SkewRibbonTensor.thm_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_certificate

/-- info: 'SkewRibbonTensor.first_change_certificate_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.first_change_certificate_inventory

/-- info: 'SkewRibbonTensor.cor_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.cor_basis

/-- info: 'SkewRibbonTensor.exists_pinned_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.exists_pinned_test

/-- info: 'SkewRibbonTensor.lem_responses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.lem_responses

/-- info: 'SkewRibbonTensor.prop_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.prop_pinned

/-- info: 'SkewRibbonTensor.lem_rank_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.lem_rank_windows

/-- info: 'SkewRibbonTensor.thm_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_local

/-- info: 'SkewRibbonTensor.FirstColumn.lem_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lem_prefix

/-- info: 'SkewRibbonTensor.FirstColumn.lem_six_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lem_six_slots

/-- info: 'SkewRibbonTensor.FirstColumn.lem_switch_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lem_switch_period

/-- info: 'SkewRibbonTensor.FirstColumn.lift_const_transitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lift_const_transitions

/-- info: 'SkewRibbonTensor.FirstColumn.lem_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lem_rigidity

/-- info: 'SkewRibbonTensor.FirstColumn.lem_shortening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.lem_shortening

/-- info: 'SkewRibbonTensor.FirstColumn.thm_first_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.FirstColumn.thm_first_column

/-- info: 'SkewRibbonTensor.exists_first_column_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.exists_first_column_test

/-- info: 'SkewRibbonTensor.exists_exact_orbitChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.exists_exact_orbitChoice

/-- info: 'SkewRibbonTensor.thm_local_tested_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.thm_local_tested_entries

/-- info: 'SkewRibbonTensor.ex36_first_column_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonTensor.ex36_first_column_example
