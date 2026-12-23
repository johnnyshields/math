/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector

/-!
# The HH asymmetric exit in the nonspanning two-tail sector

TODO-COPIED from `RibbonOrdinaryOneTailAssembly`: the statement of
`RibbonOrdinaryOneTailLowerHHExit` with phases \((s,t)\) in the nonspanning two-tail sector in
place of \((s,0)\).
-/

namespace SkewRestorationBash

open SkewGluing

/-- The HH asymmetric exit, attachment case (a), phases \((s,t)\) in the nonspanning two-tail
sector. -/
def tt_RibbonOrdinaryOneTailLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t → OneTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ)

end SkewRestorationBash
