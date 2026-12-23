/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Reduction.Defs

/-!
# Axiom footprint: the headline declarations of the Reduction modules

Each documented theorem (or the last theorem of a module with no documented one) must
depend on no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

/-- info: 'SkewRibbonRecognition.OriginalCharts.properF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SkewRibbonRecognition.OriginalCharts.properF
