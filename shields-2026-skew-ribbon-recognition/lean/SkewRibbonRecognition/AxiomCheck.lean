/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Charts.AxiomCheckRA
import SkewRibbonRecognition.Comparison.AxiomCheckRB
import SkewRibbonRecognition.Children.AxiomCheckRC
import SkewRibbonRecognition.Children.AxiomCheckRecognitionMarked
import SkewRibbonRecognition.Completion.AxiomCheckRD
import SkewRibbonRecognition.BoundaryApp.AxiomCheckRD2
import SkewRibbonRecognition.Endpoints.AxiomCheckR0
import SkewRibbonRecognition.AxiomCheckCoverage

/-!
# Axiom footprints

Builds every section guard of `shields-2026-skew-ribbon-recognition.tex` and pins the
`#print axioms` footprint of the headline results.  It imports the guards rather than the root,
so a guard that fails to build fails this module.
-/

/-- info: 'SkewRibbonRecognition.recognition_of_companion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_companion

/-- info: 'SkewRibbonRecognition.recognition_of_endpointTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_endpointTerminal

/-- info: 'SkewRibbonRecognition.recognition_of_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_endpoint

/-- info: 'SkewRibbonRecognition.recognition_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_split

/-- info: 'SkewRibbonRecognition.recognition_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_tail

/-- info: 'SkewRibbonRecognition.recognition_of_inputs_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_inputs_at

/-- info: 'SkewRibbonRecognition.Endpoints.firstGradeStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.firstGradeStatement

/-- info: 'SkewRibbonRecognition.Endpoints.allJStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.allJStatement

/-- info: 'SkewRibbonRecognition.Endpoints.endpointSplice_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.endpointSplice_statement

/-- info: 'SkewRibbonRecognition.recognition_of_lineNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.recognition_of_lineNegative
