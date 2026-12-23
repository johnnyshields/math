/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SplTailReduce
import SkewRibbonRecognition.Comparison.SplEndpointSkewZero
import SkewRibbonRecognition.Comparison.SplEndpointParts

/-!
# Axiom footprint: the tail identity as a numerator identity
-/

/-- info: 'SkewRibbonRecognition.Comparison.tail_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.tail_reduce
/-- info: 'SkewRibbonRecognition.Comparison.tail_of_skew_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.Comparison.tail_of_skew_zero

/-- info: 'SkewRibbonRecognition.endpointTailIdentity_of_skewZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointTailIdentity_of_skewZero

/-- info: 'SkewRibbonRecognition.endpointSkewZero_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.endpointSkewZero_of_parts
