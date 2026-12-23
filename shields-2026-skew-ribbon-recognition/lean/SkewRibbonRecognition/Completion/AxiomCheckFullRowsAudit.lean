/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.EndpointRecovery
import SkewRibbonRecognition.Endpoints.FirstGradeBoards
import SkewRibbonRecognition.Endpoints.FirstGradeCoupling
import SkewRibbonRecognition.BoundaryApp.EmptyCycleFlags
import SkewRibbonRecognition.Endpoints.FirstGradeAtlas
import SkewRibbonRecognition.Boundary.ZeroPortCrossed
import SkewRibbonRecognition.Endpoints.FirstGradeBlock
import SkewRibbonRecognition.BoundaryApp.WideEmpty
import SkewRibbonRecognition.BoundaryApp.WideOrdinary

/-- info: 'SkewRibbonRecognition.EndpointRec.PL_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.EndpointRec.PL_irreducible
/-- info: 'SkewRibbonRecognition.EndpointRec.PR_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.EndpointRec.PR_irreducible
/-- info: 'SkewRibbonRecognition.Endpoints.colReplaced_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.colReplaced_det_ne_zero
/-- info: 'SkewRibbonRecognition.Endpoints.coupling_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.coupling_coeff
/-- info: 'SkewRibbonRecognition.EmptyCycles.empty_cycles_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.EmptyCycles.empty_cycles_flags
/-- info: 'SkewRibbonRecognition.Endpoints.keyAdj_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.keyAdj_top
/-- info: 'SkewRibbonRecognition.ordWords_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.ordWords_reflection
/-- info: 'SkewRibbonRecognition.Endpoints.range_eq_of_coframe_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.range_eq_of_coframe_window
/-- info: 'SkewRibbonRecognition.Endpoints.rowReplaced_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.rowReplaced_det_ne_zero
/-- info: 'SkewRibbonRecognition.Endpoints.submatrix_coherentMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.submatrix_coherentMatrix
/-- info: 'SkewRibbonRecognition.wide_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wide_empty
/-- info: 'SkewRibbonRecognition.wide_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.wide_ordinary
/-- info: 'SkewRibbonRecognition.Endpoints.xBoard_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonRecognition.Endpoints.xBoard_det_ne_zero
