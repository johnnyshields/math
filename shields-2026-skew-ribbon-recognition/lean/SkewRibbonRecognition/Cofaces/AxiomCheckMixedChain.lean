/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedAntisym
import SkewRibbonRecognition.Cofaces.MixedQ1Antisym
import SkewRibbonRecognition.Cofaces.MixedHcurlChain
import SkewRibbonRecognition.Cofaces.MixedQ1Instances
import SkewRibbonRecognition.Cofaces.MixedE2T2
import SkewRibbonRecognition.Cofaces.MixedQ1T2
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw
import SkewRibbonRecognition.Cofaces.MixedQ1Raw
import SkewRibbonRecognition.Cofaces.MixedLMZero
import SkewRibbonRecognition.Cofaces.MixedKeyedBridge
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1
import SkewRibbonRecognition.Cofaces.MixedE2Decomp
import SkewRibbonRecognition.Cofaces.MixedHAFromQ1

/-- info: 'SkewRibbonRecognition.q1Raw_of_antisym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.q1Raw_of_antisym
/-- info: 'SkewRibbonRecognition.Comparison.mixed_q1_raw_antisym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_q1_raw_antisym
/-- info: 'SkewRibbonRecognition.Comparison.hcurl_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.hcurl_chain
/-- info: 'SkewRibbonRecognition.Comparison.q1Raw_all_cutoffs_unwrapped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.q1Raw_all_cutoffs_unwrapped
/-- info: 'SkewRibbonRecognition.Comparison.cutoff_level_of_wave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.cutoff_level_of_wave
/-- info: 'SkewRibbonRecognition.Comparison.t2Piece_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.t2Piece_weight
/-- info: 'SkewRibbonRecognition.Comparison.t2_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.t2_decomp
/-- info: 'SkewRibbonRecognition.Comparison.e2_q1_identity_T2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.e2_q1_identity_T2
/-- info: 'SkewRibbonRecognition.Comparison.mixed_q1_T2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_q1_T2
/-- info: 'SkewRibbonRecognition.hA_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.hA_of_raw
/-- info: 'SkewRibbonRecognition.Comparison.mixed_q1_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_q1_raw
/-- info: 'SkewRibbonRecognition.Comparison.hLM_of_coframes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.hLM_of_coframes
/-- info: 'SkewRibbonRecognition.Comparison.keyedBoundary_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.keyedBoundary_diff
/-- info: 'SkewRibbonRecognition.hkey_of_q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.hkey_of_q1
/-- info: 'SkewRibbonRecognition.t2Piece_eq_zero_of_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.t2Piece_eq_zero_of_x
/-- info: 'SkewRibbonRecognition.Comparison.e2_q1_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.e2_q1_identity
/-- info: 'SkewRibbonRecognition.Comparison.mixed_q1_identity_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_q1_identity_den
/-- info: 'SkewRibbonRecognition.hA_of_q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.hA_of_q1
