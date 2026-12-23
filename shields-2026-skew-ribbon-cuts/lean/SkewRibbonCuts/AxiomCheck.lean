/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Clips
import SkewRibbonCuts.ExamplesObstruction
import SkewRibbonCuts.ExamplesPitch
import SkewRibbonCuts.PrescribedImage
import SkewRibbonCuts.PuncturedBuffer
import SkewRibbonCuts.ResidueCopies
import SkewRibbonCuts.TreeAction

/-!
# Axiom footprint of the headline results

Pins the headline results to the standard footprint, so a `sorry` or an axiom entering
a dependency fails the build.
-/

/-- info: 'SkewRibbonCuts.Assembly.classification_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.classification_iff

/-- info: 'SkewRibbonCuts.Assembly.classification_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.classification_card

/-- info: 'SkewRibbonCuts.Assembly.paired_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.paired_lists

/-- info: 'SkewRibbonCuts.Assembly.ordinary_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.ordinary_bijection

/-- info: 'SkewRibbonCuts.lift_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.lift_equivalent

/-- info: 'SkewRibbonCuts.commonInnerWeight_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.commonInnerWeight_lift

/-- info: 'SkewRibbonCuts.lift_outers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.lift_outers

/-- info: 'SkewRibbonCuts.fold_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.fold_statement

/-- info: 'SkewRibbonCuts.foldRelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.foldRelation

/-- info: 'SkewRibbonCuts.foldCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.foldCore

/-- info: 'SkewRibbonCuts.insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.insertion

/-- info: 'SkewRibbonCuts.contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.contacts

/-- info: 'SkewRibbonCuts.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.obstruction

/-- info: 'SkewRibbonCuts.lift_iff_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.lift_iff_inventory

/-- info: 'SkewRibbonCuts.birthData_sums_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.birthData_sums_nodup

/-- info: 'SkewRibbonCuts.two_pow_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.two_pow_card_le

/-- info: 'SkewRibbonCuts.action_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.action_system

/-- info: 'SkewRibbonCuts.sigma_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.sigma_involutive

/-- info: 'SkewRibbonCuts.sigma_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.sigma_comm

/-- info: 'SkewRibbonCuts.sigma_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.sigma_gaps

/-- info: 'SkewRibbonCuts.sigma_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.sigma_classes

/-- info: 'SkewRibbonCuts.chain_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.chain_classes

/-- info: 'SkewRibbonCuts.Buffer.buffer_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Buffer.buffer_bijection

/-- info: 'SkewRibbonCuts.Buffer.buffer_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Buffer.buffer_birth

/-- info: 'SkewRibbonCuts.positions_bijection_of_inventories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.positions_bijection_of_inventories

/-- info: 'SkewRibbonCuts.short_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.short_test

/-- info: 'SkewRibbonCuts.layer_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.layer_canonical

/-- info: 'SkewRibbonCuts.layer_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.layer_abstract

/-- info: 'SkewRibbonCuts.common_inner_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.common_inner_full

/-- info: 'SkewRibbonCuts.finest_partition_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.finest_partition_coherent

/-- info: 'SkewRibbonCuts.finest_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.finest_balanced

/-- info: 'SkewRibbonCuts.finest_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.finest_le

/-- info: 'SkewRibbonCuts.finest_residues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.finest_residues

/-- info: 'SkewRibbonCuts.commonInner_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.commonInner_dvd

/-- info: 'SkewRibbonCuts.positions_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.positions_bijection

/-- info: 'SkewRibbonCuts.exchange_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.exchange_births

/-- info: 'SkewRibbonCuts.exchange_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.exchange_abstract

/-- info: 'SkewRibbonCuts.unit_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.unit_discrepancy

/-- info: 'SkewRibbonCuts.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.bridge

/-- info: 'SkewRibbonCuts.births_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.births_reflect

/-- info: 'SkewRibbonCuts.markedPoly_sum_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.markedPoly_sum_coeff

/-- info: 'SkewRibbonCuts.obstruction_fitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.obstruction_fitted

/-- info: 'SkewRibbonCuts.obstruction_fitted_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.obstruction_fitted_of_profile

/-- info: 'SkewRibbonCuts.Examples.pitch_colors_spacing6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_colors_spacing6

/-- info: 'SkewRibbonCuts.Examples.pitch_hasProfile3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_hasProfile3

/-- info: 'SkewRibbonAYB.Assembly.canonical_list_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonAYB.Assembly.canonical_list_unconditional

/-- info: 'SkewRibbonCuts.Assembly.main_iff_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.main_iff_inventory

/-- info: 'SkewRibbonCuts.Assembly.main_card_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.main_card_inventory

/-- info: 'SkewRibbonCuts.Assembly.common_inner_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Assembly.common_inner_cuts

/-- info: 'SkewRibbonAYB.schur_eq_iff_G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonAYB.schur_eq_iff_G_eq

/-- info: 'SkewRibbonCuts.births_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.births_comm

/-- info: 'SkewRibbonCuts.Examples.turn_halfturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_halfturns

/-- info: 'SkewRibbonCuts.Examples.turn_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_reversal

/-- info: 'SkewRibbonCuts.Examples.turn_reversal_141' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_reversal_141

/-- info: 'SkewRibbonCuts.Examples.turn_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_births

/-- info: 'SkewRibbonCuts.Examples.turn_H3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_H3

/-- info: 'SkewRibbonCuts.Examples.turn_H5_H6_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_H5_H6_connected

/-- info: 'SkewRibbonCuts.Examples.turn_image_214' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_image_214

/-- info: 'SkewRibbonCuts.Examples.seat_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_words

/-- info: 'SkewRibbonCuts.Examples.seat_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_counts

/-- info: 'SkewRibbonCuts.Examples.seat_not_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_not_equivalent

/-- info: 'SkewRibbonCuts.Examples.seat_interleavings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_interleavings

/-- info: 'SkewRibbonCuts.Examples.seat_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_samples

/-- info: 'SkewRibbonCuts.Examples.seat_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.seat_insertion

/-- info: 'SkewRibbonCuts.Examples.pitch_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_words

/-- info: 'SkewRibbonCuts.Examples.pitch_inventories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_inventories

/-- info: 'SkewRibbonCuts.Examples.pitch_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_switches

/-- info: 'SkewRibbonCuts.Examples.pitch_spacing3_births' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_spacing3_births

/-- info: 'SkewRibbonCuts.Examples.pitch_inner_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_inner_weight

/-- info: 'SkewRibbonCuts.Examples.pitch_spacing6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_spacing6

/-- info: 'SkewRibbonCuts.Examples.pitch_lift_fails_spacing6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.pitch_lift_fails_spacing6

/-- info: 'SkewRibbonCuts.Examples.clips_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.clips_words

/-- info: 'SkewRibbonCuts.Examples.clips_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.clips_lift

/-- info: 'SkewRibbonCuts.Examples.clips_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.clips_windows

/-- info: 'SkewRibbonCuts.Examples.turn_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.turn_buffer

/-- info: 'SkewRibbonCuts.Examples.obs_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_counts

/-- info: 'SkewRibbonCuts.Examples.obs_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_hypotheses

/-- info: 'SkewRibbonCuts.Examples.obs_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_obstruction

/-- info: 'SkewRibbonCuts.Examples.obs_fitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_fitted

/-- info: 'SkewRibbonCuts.Examples.obs_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_contacts

/-- info: 'SkewRibbonCuts.Examples.obs_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.obs_insertion

/-- info: 'SkewRibbonCuts.Examples.ci_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.ci_instance

/-- info: 'SkewRibbonCuts.Examples.ci_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.ci_witness

/-- info: 'SkewRibbonCuts.Exchange.exchange_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.exchange_component

/-- info: 'SkewRibbonCuts.Exchange.exceptional_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.exceptional_pairs

/-- info: 'SkewRibbonCuts.balanced_iff_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.balanced_iff_parity

/-- info: 'SkewRibbonCuts.Exchange.tripleStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.tripleStep

/-- info: 'SkewRibbonCuts.Exchange.recursiveBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.recursiveBuffer

/-- info: 'SkewRibbonCuts.Exchange.punctured_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.punctured_buffer

/-- info: 'SkewRibbonCuts.Exchange.sampled_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.sampled_buffer

/-- info: 'SkewRibbonCuts.Exchange.encode_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Exchange.encode_bijective

/-- info: 'SkewRibbonCuts.ReturnPath.one_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.ReturnPath.one_crossing

/-- info: 'SkewRibbonCuts.births_sample_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.births_sample_of_dvd

/-- info: 'SkewRibbonCuts.finest_residue_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.finest_residue_copy

/-- info: 'SkewRibbonCuts.exchange_clips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.exchange_clips

/-- info: 'SkewRibbonCuts.geometric_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.geometric_modulus

/-- info: 'SkewRibbonCuts.Runs.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Runs.ordinary

/-- info: 'SkewRibbonCuts.Runs.lift_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Runs.lift_runs

/-- info: 'SkewRibbonCuts.balanced_iff_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.balanced_iff_joint

/-- info: 'SkewRibbonCuts.Examples.prescribed_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Examples.prescribed_turn

/-- info: 'SkewRibbonCuts.cube_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.cube_class

/-- info: 'SkewRibbonCuts.commuting_reversals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.commuting_reversals

/-- info: 'SkewRibbonCuts.node_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.node_maps

/-- info: 'SkewRibbonCuts.leaf_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.leaf_transport

/-- info: 'SkewRibbonCuts.Runs.treeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Runs.treeEquiv

/-- info: 'SkewRibbonCuts.Runs.tree_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonCuts.Runs.tree_commutes
