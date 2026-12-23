/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PositiveAntiMap

/-!
# Axiom footprint guard for the antitransposed composition map

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.compositionMap_anti_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compositionMap_anti_ord

/-- info: 'SkewRibbonPeriod.calibratedH_anti_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms calibratedH_anti_iff


end SkewRibbonPeriod
