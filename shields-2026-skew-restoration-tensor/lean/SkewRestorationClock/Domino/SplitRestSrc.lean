/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitRestSrc.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SplitRestTwoVal
import SkewRestorationClock.Windows.BordersWinThinMate

/-!
# The two-valuedness of the window corners, from the source board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case).

`RibbonSourceCornerTwoValues`: the corners `L_F[j p, j p + w]` of the source board `F` of a proper
legal chart over a ribbon outer, at the internal windows `j p`, take at most two values (zero
included).  The corners of a mate at a window are the source corners at that window, as an
unordered pair of the plain and turned corner (`corner_pair_of_cuts`), and the turned corner at
`j p` is the plain one at `(M - j) p`; so every mate corner is a source corner at some internal
window, and `RibbonCornerTwoValues` follows (`ribbonCornerTwoValues_of_source`).
`ribbonSelIncl_of_sourceTwoValues_final`: `RibbonSelIncl` from `RibbonSourceCornerTwoValues`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The window corners of the source over a ribbon outer take at most two values.** -/
def RibbonSourceCornerTwoValues : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells → 0 < χ.ω.width →
    ∀ i k l : ℕ, 1 ≤ i → i < span χ.D → 1 ≤ k → k < span χ.D → 1 ≤ l → l < span χ.D →
      blk (Prof.properPaddedInverse PF) (i * p) (i * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        blk (Prof.properPaddedInverse PF) (k * p) (k * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ∨
      blk (Prof.properPaddedInverse PF) (k * p) (k * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        blk (Prof.properPaddedInverse PF) (l * p) (l * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ∨
      blk (Prof.properPaddedInverse PF) (i * p) (i * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) =
        blk (Prof.properPaddedInverse PF) (l * p) (l * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width)

set_option maxHeartbeats 1600000 in
-- the eight cuts at each window come from the heights of the chart
/-- **`RibbonCornerTwoValues` from the source statement.** -/
theorem ribbonCornerTwoValues_of_source (h : RibbonSourceCornerTwoValues) :
    RibbonCornerTwoValues := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm i k l hi1 hi2 hk1 hk2 hl1 hl2
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  set M := span χ.D with hMdef
  set w := χ.ω.width with hw
  have hcuts : ∀ j, j < M →
      (IsCut (Prof.properPaddedInverse PF) (j * p) ∧
        IsCut (Prof.properPaddedInverse PF) (j * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p + (w + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (j * p + (w + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, hF2, hH2⟩ := head_cuts_of_heights PF PH hS hp1 hspanP h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hF2 hH2
    exact ⟨hF2, hH2⟩
  have hK : ∀ j, j < M →
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
        blk (Prof.properPaddedInverse PF) ((M - j) * p) ((M - j) * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    have e : (M - j) * p + (w + 1) + j * p = Prof.span PF + 1 := by
      have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    exact corner_blk_antiT e _
  -- every mate corner at an internal window is a source corner at an internal window
  have hmem : ∀ j, 1 ≤ j → j < M → ∃ a, 1 ≤ a ∧ a < M ∧
      blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) =
        blk (Prof.properPaddedInverse PF) (a * p) (a * p) (w + 1) 0 (Fin.last w) := by
    intro j hj1 hj2
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hcuts j hj2
    have hw' : j * p + (w + 1) ≤ Prof.span PF + 1 := hwin j hj2
    have hpair := Windows.corner_pair_of_cuts PF PH hS hm hwpos hw' a1 a2 a3 a4 b1 b2 b3 b4
    simp only at hpair
    rcases hpair with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact ⟨j, hj1, hj2, e1.symm⟩
    · refine ⟨M - j, by omega, by omega, ?_⟩
      rw [← hK j hj2]; exact e2.symm
  obtain ⟨a, ha1, ha2, ea⟩ := hmem i hi1 hi2
  obtain ⟨b, hb1, hb2, eb⟩ := hmem k hk1 hk2
  obtain ⟨c, hc1, hc2, ec⟩ := hmem l hl1 hl2
  rw [ea, eb, ec]
  exact h F χ p hχ hF hD PF v hFeq hwpos a b c ha1 ha2 hb1 hb2 hc1 hc2

/-- **`RibbonSelIncl` from `RibbonSourceCornerTwoValues`.** -/
theorem ribbonSelIncl_of_sourceTwoValues_final (h : RibbonSourceCornerTwoValues) :
    RibbonSelIncl :=
  ribbonSelIncl_of_twoValues_final (ribbonCornerTwoValues_of_source h)

end SkewRestorationClock.Domino
