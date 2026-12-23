/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCompose

/-!
# Axiom guard for the residue lists

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.betaX_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaX_coreDiagram
/-- info: 'SkewRibbonPeriod.betaY_coreDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaY_coreDiagram
/-- info: 'SkewRibbonPeriod.betaX_eq_core_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaX_eq_core_union
/-- info: 'SkewRibbonPeriod.betaY_eq_core_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaY_eq_core_union
/-- info: 'SkewRibbonPeriod.residue_betaX_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_betaX_compose
/-- info: 'SkewRibbonPeriod.residue_betaY_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms residue_betaY_compose

end SkewRibbonPeriod
