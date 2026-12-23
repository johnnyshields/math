/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.TransportsProofs
import SkewRibbonRecognition.Completion.JointDefinition
import SkewRibbonRecognition.Comparison.SourceChartLemma
import SkewRibbonRecognition.Completion.EndpointField
import SkewRibbonRecognition.Completion.LineFinerFlags
import SkewRibbonRecognition.Completion.LineRowSplit
import SkewRibbonRecognition.Completion.Activation

/-!
# Axiom guard for the line-finer and bookkeeping modules

Pins the axiom footprint of the whole-mark transports, the joint package, the source chart lemma,
the endpoint-product irreducibility over the moment field, the line-finer flag windows and row
split, and the activation lemma's proved halves.
-/

/-- info: 'SkewRibbonRecognition.rtTransports_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.rtTransports_proved

/-- info: 'SkewRibbonRecognition.jointLower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.jointLower_iff

/-- info: 'SkewRibbonRecognition.Comparison.sourceChartLemma_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.sourceChartLemma_proved

/-- info: 'SkewRibbonRecognition.Comparison.mixed_chart_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Comparison.mixed_chart_injective

/-- info: 'SkewRibbonRecognition.endpointFieldIrreducible_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.endpointFieldIrreducible_proved

/-- info: 'SkewRibbonRecognition.PL_irreducible_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.PL_irreducible_field

/-- info: 'SkewRibbonRecognition.PR_irreducible_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.PR_irreducible_field

/-- info: 'SkewRibbonRecognition.lineFlags_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineFlags_window

/-- info: 'SkewRibbonRecognition.lineRowCompanion_iff_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.lineRowCompanion_iff_split

/-- info: 'SkewRibbonRecognition.phActivation_of_globalScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.phActivation_of_globalScalar

/-- info: 'SkewRibbonRecognition.activation_of_rowMarks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.activation_of_rowMarks

/-- info: 'SkewRibbonRecognition.activation_mates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.activation_mates
