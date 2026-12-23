/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SplEndpointChain
import SkewRibbonRecognition.Comparison.SplMateCol

/-!
# Axiom footprint: the endpoint splice scalar chain
-/

/-- info: 'SkewRibbonRecognition.mate_col_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.mate_col_mem

/-- info: 'SkewRibbonRecognition.endpointL1_of_mates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointL1_of_mates

/-- info: 'SkewRibbonRecognition.endpointL2_of_mates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointL2_of_mates

/-- info: 'SkewRibbonRecognition.endpointParts_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointParts_of_inputs

/-- info: 'SkewRibbonRecognition.endpointSpliceScalar_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointSpliceScalar_of_chain

/-- info: 'SkewRibbonRecognition.endpointSpliceScalar_of_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointSpliceScalar_of_halfTurn
