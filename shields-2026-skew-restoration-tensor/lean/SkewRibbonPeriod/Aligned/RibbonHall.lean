-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/RibbonHall.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/RibbonHall.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/RibbonHall.lean (dependency closure of the cell admission)
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama
import SkewGluing.OlsonHarris.Plan.EdgeCase.Ribbons
import SkewGluing.OlsonHarris.Plan.CornerCase.CSign.Height
import SkewGluing.CellSchur

/-!
# The penultimate Hall derivative of a ribbon

Formalizes `eq:source-high-current` in `shields-2026-skew-ribbon-period.tex`, section "Integral
cuts with a cell-only proper interior", "Application to the original aligned comparison"
(`app:cell-cut`): for a ribbon `D` of `M ≥ 2` cells, `δ_{M-1} s_D = ε h_1` with
`ε ∈ {-1, 0, 1}`.

**Differs from the paper's route.**  The paper reads `ε` off the complete ribbon coarsening
expansion.  Here Murnaghan--Nakayama removes a left ribbon of size `M - 1`, which leaves one cell;
such a ribbon starts at the first or the second diagonal of `D`, and when both are removable their
heights differ by one, so their signs cancel.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial

theorem minContent_segment {X : Diagram} {c0 : ℤ} {n : ℕ} (hn : 0 < n) :
    minContent (segment X c0 n) = c0 := by
  have hmem : c0 ∈ contents (segment X c0 n) := by
    unfold contents
    refine Finset.mem_image.2 ⟨(diagLo X c0, diagLo X c0 + c0),
      mem_segment.2 ⟨c0, le_rfl, by omega, rfl⟩, by simp [content]⟩
  refine le_antisymm (minContent_le hmem) ?_
  have hne : (contents (segment X c0 n)).Nonempty := ⟨c0, hmem⟩
  simp only [minContent, hne, ↓reduceDIte]
  refine Finset.le_min' _ _ _ fun k hk => ?_
  unfold contents at hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨c, hc1, -, rfl⟩ := mem_segment.1 hz
  simp [content]; omega

/-- **`δ_{M-1} s_D = ε h_1`** for a ribbon `D` of `M ≥ 2` cells, with `ε ∈ {-1, 0, 1}`. -/
theorem pDeriv_ribbon_pred {D : Diagram} (hD : Plan.IsRibbon D) (hM : 2 ≤ D.card) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1 ∨ ε = -1) ∧
      pDeriv (D.card - 1) (cellSchur D) = (ε : Lambda) * X 1 := by
  have hm : 0 < D.card - 1 := by omega
  have hDc := hD.1
  rw [pDeriv_cellSchur_left hDc.1 hm]
  unfold ribbonSumLeft
  set S := leftRibbons D (D.card - 1) with hS
  have hsing : ∀ Y ∈ S, cellSchur (D \ Y) = X 1 := by
    intro Y hY
    obtain ⟨hYX, hc, -, -⟩ := mem_leftRibbons.1 hY
    have h1 : (D \ Y).card = 1 := by rw [Finset.card_sdiff_of_subset hYX]; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    rw [hx, cellSchur_singleton]
  rw [Finset.sum_congr rfl fun Y hY => by rw [hsing Y hY], ← Finset.sum_mul]
  refine ⟨∑ Y ∈ S, ribbonSign Y, ?_, by push_cast; ring⟩
  -- the two candidates
  set μ := minContent D with hμ
  have hspan : (D.card : ℤ) = maxContent D - μ + 1 := by
    rw [← span_eq_of_isConnectedSkew hDc]; exact_mod_cast hD.2
  set Y1 := segment D μ (D.card - 1) with hY1
  set Y2 := segment D (μ + 1) (D.card - 1) with hY2
  have hmin1 : minContent Y1 = μ := minContent_segment hm
  have hmin2 : minContent Y2 = μ + 1 := minContent_segment hm
  have hne : Y1 ≠ Y2 := fun h => by
    have := hmin1; rw [h, hmin2] at this; omega
  have hsub : ∀ Y ∈ S, Y = Y1 ∨ Y = Y2 := by
    intro Y hY
    obtain ⟨c0, h1, h2, -, -, rfl⟩ := (mem_leftRibbons_iff_segment hDc hm).1 hY
    have : c0 = μ ∨ c0 = μ + 1 := by push_cast at h2; omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- both removable: the heights differ by one
  have hboth : Y1 ∈ S → Y2 ∈ S → ribbonSign Y1 + ribbonSign Y2 = 0 := by
    intro h1 h2
    obtain ⟨c1, -, -, -, he1, hc1⟩ := (mem_leftRibbons_iff_segment hDc hm).1 h1
    obtain ⟨c2, -, -, hs2, -, hc2⟩ := (mem_leftRibbons_iff_segment hDc hm).1 h2
    have hc1' : c1 = μ := by
      have := minContent_segment (X := D) (c0 := c1) hm
      rw [← hc1, hmin1] at this; exact this.symm
    have hc2' : c2 = μ + 1 := by
      have := minContent_segment (X := D) (c0 := c2) hm
      rw [← hc2, hmin2] at this; exact this.symm
    subst hc1' hc2'
    have hb1 : bitA D (μ + ((D.card - 1 : ℕ) : ℤ)) = 0 := by
      rcases he1 with h | h
      · push_cast at h; omega
      · exact h
    have hb2 : bitA D (μ + 1) = 1 := by
      rcases hs2 with h | h
      · omega
      · exact h
    have ht1 := Corner.CSign.ribbonHeight_of_mem_leftRibbons hDc hm h1 hmin1
    have ht2 := Corner.CSign.ribbonHeight_of_mem_leftRibbons hDc hm h2 hmin2
    unfold bitA at hb1 hb2
    rw [show μ + 1 - 1 = μ by ring] at hb2
    rw [show μ + 1 + ((D.card - 1 : ℕ) : ℤ) - 1 = μ + ((D.card - 1 : ℕ) : ℤ) by ring] at ht2
    have hh : ribbonHeight Y1 = ribbonHeight Y2 + 1 := by omega
    unfold ribbonSign; rw [hh, pow_succ]; ring
  have hval : ∀ Y : Diagram, ribbonSign Y = 1 ∨ ribbonSign Y = -1 := fun Y => by
    unfold ribbonSign; exact neg_one_pow_eq_or ℤ _
  have hsum : ∑ Y ∈ S, ribbonSign Y =
      (if Y1 ∈ S then ribbonSign Y1 else 0) + (if Y2 ∈ S then ribbonSign Y2 else 0) := by
    rw [← Finset.sum_pair (f := fun Y => if Y ∈ S then ribbonSign Y else 0) hne,
      Finset.sum_ite_mem, Finset.inter_eq_right.2]
    intro Y hY
    rcases hsub Y hY with rfl | rfl <;> simp
  rw [hsum]
  by_cases h1 : Y1 ∈ S <;> by_cases h2 : Y2 ∈ S
  · simp only [h1, h2, ite_true]; left; exact hboth h1 h2
  · simp only [h1, h2, ite_true, ite_false, add_zero]
    rcases hval Y1 with h | h <;> simp [h]
  · simp only [h1, h2, ite_true, ite_false, zero_add]
    rcases hval Y2 with h | h <;> simp [h]
  · simp [h1, h2]

end SkewRibbonPeriod
