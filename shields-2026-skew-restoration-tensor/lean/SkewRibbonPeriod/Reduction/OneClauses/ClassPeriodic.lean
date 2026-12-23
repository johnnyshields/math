-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/ClassPeriodic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/ClassPeriodic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/ClassPeriodic.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoClassPeriodic
import SkewRibbonPeriod.Reduction.One.GeometryBands

/-!
# The class positions of the one-coincident source are `A`-periodic off the seams

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:one-coincident-entry`): the row coding has only the initial and terminal corrections, both
outside the internal marked bands, so the band `i + A` is a translate of the band `i` for
`i % A ≠ 0`.  The window shift on a ribbon outer (`coinFrame_window_shift`) does not use the
other mark.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **`CoincidentClassPeriodic`.** -/
theorem coincidentClassPeriodic : CoincidentClassPeriodic := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp φ i hi hiA hm
  obtain ⟨-, -, -, -, hSD, cf, hA, -, -, hug, -, -⟩ := hyp
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) κ.ω.width (span χS.D) := by
    rw [hSD]; rw [← hA]; exact cf
  obtain ⟨v, hv, h⟩ := coinFrame_window_shift hcf hug (by rw [hSD]; exact hiA) hm
  exact classCuts_iff_of_window hi hiA hv h φ

end SkewRibbonPeriod
