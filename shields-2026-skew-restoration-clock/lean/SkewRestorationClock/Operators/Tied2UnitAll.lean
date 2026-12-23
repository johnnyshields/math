/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2Unit

/-!
# `lem:tied` for units, every width

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Apply `lem:stationary` with the whole driver to this subinterval, or omit
it if empty."

`lem_tied_chart_unit_all` is `lem_tied_chart_unit` for every width `w`: for `w ≥ 2` it is
`lem_tied_chart_unit`; for `w = 1` the middle `[1, 0]` is empty and the claim is the trailing column;
for `w = 0` the window has no column other than `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- **The proper board of the mate profile has a selection.** -/
theorem exists_mate_board {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hposs : 0 < SkewGluing.span PF.cells := by
    have hB := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew hB
    have h2 := minContent_le (maxContent_mem hB.2.1)
    omega
  obtain ⟨CH, IH, hH, -⟩ := board_of_profile PH ⟨SkewGluing.span PF.cells, hposs⟩ hsp
    (Prof.span PF) hm
  exact ⟨CH, IH, hH⟩

/-- **`lem:tied` for units, every width.** -/
theorem lem_tied_chart_unit_all {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + 1) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + 1))
    (hwfull : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1)
    (hTrail : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width ≤ (x : ℕ) → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), χ.ω.width ≤ (x : ℕ) →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 → x ∈ winSel (t * p) χ.ω.width hwfull CH →
        winEmb 0 χ.ω.width (by omega) x ∈ CH) ∧
      (∀ x : Fin (χ.ω.width + 1), x ≠ 0 →
        x ∈ winSel (t * p) χ.ω.width hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 χ.ω.width (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  rcases Nat.lt_or_ge 1 χ.ω.width with h | h
  · obtain ⟨w', hw'⟩ : ∃ w', χ.ω.width = 2 + w' := ⟨χ.ω.width - 2, by omega⟩
    exact lem_tied_chart_unit hchart hF' hD PF PH v hFeq hS hm ht1 ht hw' hnosp hcutM hwfull hTrail
  · obtain ⟨CH, IH, hH⟩ := exists_mate_board PF PH hS hm
    obtain ⟨hT1, hT2⟩ := hTrail CH IH hH
    refine ⟨CH, IH, hH, ?_, ?_⟩
    · intro x hx0 hx
      have : (x : ℕ) ≠ 0 := fun h0 => hx0 (Fin.ext (by simpa using h0))
      exact hT1 x (by omega) hx
    · intro x hx0 hx
      have : (x : ℕ) ≠ 0 := fun h0 => hx0 (Fin.ext (by simpa using h0))
      exact hT2 x (by omega) hx

end SkewRestorationClock.Operators
