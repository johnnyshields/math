/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionMaskTag
import SkewRibbonRecognition.Completion.SourceReductionMaskBordered

/-!
# Axiom footprint of the restoration kernel

The four channels of the bordered inverse sandwich, the kernel of the actual source, its budget over
the native lists and ports, and its compensated derivative.

Sorry-free.
-/

/-- info: 'SkewRibbonRecognition.inv_fromBlocks_channels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.inv_fromBlocks_channels

/-- info: 'SkewRibbonRecognition.four_channels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.four_channels

/-- info: 'SkewRibbonRecognition.diagonal_inv_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.diagonal_inv_of_ne

/-- info: 'SkewRibbonRecognition.e_four_channels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.e_four_channels

/-- info: 'SkewRibbonRecognition.e_main_channel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.e_main_channel

/-- info: 'SkewRibbonRecognition.eNormKernel_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eNormKernel_apply

/-- info: 'SkewRibbonRecognition.ellNum_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ellNum_zdeg

/-- info: 'SkewRibbonRecognition.uNum_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.uNum_zdeg

/-- info: 'SkewRibbonRecognition.kernelNum_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.kernelNum_zdeg

/-- info: 'SkewRibbonRecognition.native_kernelNum_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.native_kernelNum_zdeg

/-- info: 'SkewRibbonRecognition.chain_labels_bounds_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chain_labels_bounds_gen

/-- info: 'SkewRibbonRecognition.chain_sum_pot_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.chain_sum_pot_balance

/-- info: 'SkewRibbonRecognition.restoreKernel_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.restoreKernel_map

/-- info: 'SkewRibbonRecognition.e_kernelNum_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.e_kernelNum_zdeg

/-- info: 'SkewRibbonRecognition.eKernel_raised_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.eKernel_raised_eq

/-- info: 'SkewRibbonRecognition.subst_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.subst_zdeg

/-- info: 'SkewRibbonRecognition.e_kernelNum_subst_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.e_kernelNum_subst_zdeg

/-- info: 'SkewRibbonRecognition.dD_substΨ_zdeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.dD_substΨ_zdeg

/-- info: 'SkewRibbonRecognition.raised_entry_zdeg_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.raised_entry_zdeg_native
