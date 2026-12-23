/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitRestTwoVal.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SplitRestExcl

/-!
# The corner exclusion from the two-valuedness of the window corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case).

`RibbonCornerTwoValues`: for a proper legal chart over a ribbon outer and a mate `PH`, the corners
`L[j p, j p + w]` of the mate board at the internal windows `j p`, `1 ≤ j < span D`, take at most
two values (zero included): among any three internal windows two corners agree.  The turned corner
at `j p` is the plain corner at `(M - j) p` (`corner_blk_antiT`).
`ribbonCornerExclusion_of_twoValues`: this gives `RibbonCornerExclusion`.  If the plain and turned
corners at `j p` are nonzero and different while both corners at `p` vanish, the corners at `j p`,
`(M - j) p` and `p` are three different values.
`ribbonSelIncl_of_twoValues_final`: `RibbonSelIncl` from `RibbonCornerTwoValues` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The window corners of a mate over a ribbon outer take at most two values.** -/
def RibbonCornerTwoValues : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF,
    ∀ i k l : ℕ, 1 ≤ i → i < span χ.D → 1 ≤ k → k < span χ.D → 1 ≤ l → l < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) =
        blk (hm ▸ Prof.properPaddedInverse PH) (k * p) (k * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ∨
      blk (hm ▸ Prof.properPaddedInverse PH) (k * p) (k * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) =
        blk (hm ▸ Prof.properPaddedInverse PH) (l * p) (l * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ∨
      blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) =
        blk (hm ▸ Prof.properPaddedInverse PH) (l * p) (l * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width)

/-- **`RibbonCornerExclusion` from `RibbonCornerTwoValues`.** -/
theorem ribbonCornerExclusion_of_twoValues (h : RibbonCornerTwoValues) : RibbonCornerExclusion := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor j hj1 hj2 hP hM hne
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  set M := span χ.D with hMdef
  have hmwa : ∀ j, j < M → j * p + (χ.ω.width + 1) + (M - j) * p = Prof.span PF + 1 := by
    intro j hj
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcK : ∀ j, j < M →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) =
        blk (hm ▸ Prof.properPaddedInverse PH) ((M - j) * p) ((M - j) * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) := by
    intro j hj
    have e : (M - j) * p + (χ.ω.width + 1) + j * p = Prof.span PF + 1 := by
      have := hmwa j hj; omega
    exact corner_blk_antiT e (hm ▸ Prof.properPaddedInverse PH)
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, -, -, -⟩ := hcon
  rw [hcK j (by omega)] at hM hne
  have key := h F χ p hχ hF hD PF v hFeq PH hS hwpos hm j (M - j) 1 hj1 (by omega) (by omega)
    (by omega) le_rfl (by omega)
  rcases key with k | k | k
  · exact hne k
  · exact hM (k.trans c1)
  · exact hP (k.trans c1)

/-- **`RibbonSelIncl` from `RibbonCornerTwoValues` alone.** -/
theorem ribbonSelIncl_of_twoValues_final (h : RibbonCornerTwoValues) : RibbonSelIncl :=
  ribbonSelIncl_of_exclusion_final (ribbonCornerExclusion_of_twoValues h)

end SkewRestorationClock.Domino
