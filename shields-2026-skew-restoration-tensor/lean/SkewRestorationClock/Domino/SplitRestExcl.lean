/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitRestExcl.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SplitRestWeak

/-!
# `RibbonNeighborBoth` from a corner exclusion

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case).

`RibbonCornerExclusion`: at an internal window `j p` where both mate corners are nonzero, the end
window `p` has a nonzero plain or turned corner, or the window `(j + 1) p` does, provided the two
corners at `j p` are different (equivalently `δ_j ≠ 0`).  It is a statement about the corners of the
two boards alone.  `ribbonNeighborBoth_of_exclusion`: it gives
`RibbonNeighborBoth`, because a nonzero corner at an internal index forces `X_i = 0`
(`split_facts_of_pair`), so the two nonzero deviations of the clause cannot occur.
`ribbonSelIncl_of_exclusion_final`: `RibbonSelIncl` from `RibbonCornerExclusion` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **A window with both mate corners nonzero and different excludes a doubly nonspanning end
window.** -/
def RibbonCornerExclusion : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
    ∀ j, 1 ≤ j → j + 1 < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
      blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) →
      (blk (hm ▸ Prof.properPaddedInverse PH) (1 * p) (1 * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (1 * p) (1 * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (hm ▸ Prof.properPaddedInverse PH) ((j + 1) * p) ((j + 1) * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((j + 1) * p) ((j + 1) * p)
          (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0)

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
/-- **`RibbonNeighborBoth` from `RibbonCornerExclusion`.** -/
theorem ribbonNeighborBoth_of_exclusion (he : RibbonCornerExclusion) : RibbonNeighborBoth := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB j hj1 hj2
    hP hM hδ hX1 hXk
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨hW, hfacts⟩ := split_facts_of_pair PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
    hsrcIncl hs1 hs2 hcor
  obtain ⟨hxz, -⟩ := hfacts S hSA hSB
  have hne : blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠
      blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) := by
    obtain ⟨hlP, hlM⟩ := split_lam_of_pair PF PH hS hp1 hspanP h1 h2 hm hwin (s₀ := s₀) S hSA hSB
      j hj1 (by omega)
    intro heq
    apply hδ
    have : S.lamP j * constantCoeff W = S.lamM j * constantCoeff W := by rw [hlP, hlM, heq]
    simp [HeadSplit.delta, mul_right_cancel₀ hW this]
  rcases he F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor j hj1 hj2 hP hM hne with
    h | h | h | h
  · exact absurd (hxz 1 le_rfl (by omega) (Or.inl h)) hX1
  · exact absurd (hxz 1 le_rfl (by omega) (Or.inr h)) hX1
  · exact absurd (hxz (j + 1) (by omega) hj2 (Or.inl h)) hXk
  · exact absurd (hxz (j + 1) (by omega) hj2 (Or.inr h)) hXk

/-- **`RibbonSelIncl` from `RibbonCornerExclusion` alone.** -/
theorem ribbonSelIncl_of_exclusion_final (he : RibbonCornerExclusion) : RibbonSelIncl :=
  ribbonSelIncl_of_neighborBoth_final (ribbonNeighborBoth_of_exclusion he)

end SkewRestorationClock.Domino
