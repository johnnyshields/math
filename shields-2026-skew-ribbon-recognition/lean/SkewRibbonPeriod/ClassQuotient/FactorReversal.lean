-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/ClassQuotient/FactorReversal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.CoreClass.FactorReversal

/-!
# Factor-reversal exhaustion below the current area

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:lower-full`), the factor-reversal exhaustion clause, for a single tower:
the form of `towers_exhaust_below` at one presentation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- Under `JointBelow n`, a complete source-minimal tower with value of area less than `n` has
reversal family equal to the connected Schur class of its value. -/
theorem factor_reversal_exhaustion {n : ℕ} (hJ : JointBelow n) {π : Presentation}
    (hπ : π.IsCompleteTower) (hn : π.value.card < n) :
    π.reversalFamily = {G | connectedClass (cellSchur π.value) G} :=
  towers_exhaust_below hJ π hπ hn

end SkewRibbonPeriod
