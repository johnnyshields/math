/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2Delta
import SkewRestorationClock.Operators.Tied2MiddleChart
import SkewRestorationClock.Ribbon.Homog.Tied2Rank

/-!
# `lem:tied` for units: the case `d = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Thus `lem:threshold` excludes the excess, also for units.  The first and
last middle determinants and ranks agree.  Apply `lem:stationary` with the whole driver to this
subinterval, or omit it if empty.  Combining the three intervals proves the inclusion."

When the common top color has span `d = 0` the leading interval is the single column `0`, which the
statement excludes, and the trailing interval is the single column `w`.  `lem_tied_chart_unit` is
`lem_tied_chart_of_counts` at `d = 0`: the middle `[1, w - 1]` needs no tied signature, since there is
no position inside the leading window (`hcross` of the middle statements is vacuous).  The inputs are
`hnosp`, the cuts of the mate after the leading position (`hcutM`) and the trailing column `hTrail`.
`lem_tied_chart_unit_all` covers every width: `w = 0` is vacuous, `w = 1` has an empty middle.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Ribbon.Homog

/-- **`lem:tied` for units, the three intervals, with no rank input.** -/
theorem lem_tied_chart_unit {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t w' : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hw' : χ.ω.width = 2 + w')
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
  obtain ⟨eF, heF⟩ := exists_sorted_pairing
    (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
  have hweakF := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) eF heF
  have hcross : (∀ q, t * p < q → q ≤ t * p + 0 → 0 < cross eF q) ∧
      (∀ q, t * p < q → q ≤ t * p + 0 → 0 < cross (turnPair eF) q) :=
    ⟨fun q h1 h2 => by omega, fun q h1 h2 => by omega⟩
  have hw0 : (0 : ℕ) + 1 + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hwi : (0 : ℕ) + 1 + t * p + (w' + 1) ≤ Prof.span PF + 1 := by omega
  have hrank := tied_middle_rank_cross (d := 0) hchart hF' hD PF PH v hFeq hS hm ht1 ht (by omega)
    hnosp hcutM hwfull eF heF hweakF hcross
  have hΔ := lem_tied_hDelta_cross (d := 0) hchart hF' hD PF PH v hFeq hS hm ht1 ht (by omega)
    hnosp hcutM hwfull eF heF hweakF hcross hrank
  obtain ⟨CH2, IH2, hH2, ⟨m1, -⟩, ⟨m3, -⟩⟩ := lem_tied_middle_chart_any (d := 0) hchart hF' hD PF PH
    v hFeq hS hm ht1 ht (by omega) hnosp hcutM hΔ hwi hw0
  obtain ⟨hT1, hT2⟩ := hTrail CH2 IH2 hH2
  refine ⟨CH2, IH2, hH2, ?_, ?_⟩
  · intro x hx0 hx
    by_cases h2 : χ.ω.width ≤ (x : ℕ)
    · exact hT1 x h2 hx
    · have hy : (x : ℕ) - 1 < w' + 1 := by omega
      have hmem : (⟨(x : ℕ) - 1, hy⟩ : Fin (w' + 1)) ∈
          winSel (0 + 1 + t * p) w' hwi CH2 := by
        rw [mem_winSel_iff] at hx ⊢
        have : winEmb (0 + 1 + t * p) w' hwi ⟨(x : ℕ) - 1, hy⟩ =
            winEmb (t * p) χ.ω.width hwfull x := by
          apply Fin.ext; simp only [winEmb]
          have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
          omega
        rw [this]; exact hx
      rw [m1] at hmem
      rw [mem_winSel_iff] at hmem
      have : winEmb (0 + 1) w' hw0 ⟨(x : ℕ) - 1, hy⟩ = winEmb 0 χ.ω.width (by omega) x := by
        apply Fin.ext; simp only [winEmb]
        have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
        omega
      rwa [this] at hmem
  · intro x hx0 hx
    by_cases h2 : χ.ω.width ≤ (x : ℕ)
    · exact hT2 x h2 hx
    · have hy : (x : ℕ) - 1 < w' + 1 := by omega
      have hmem : (⟨(x : ℕ) - 1, hy⟩ : Fin (w' + 1)) ∈
          winSel (0 + 1 + t * p) w' hwi (IH2.map Fin.revPerm.toEmbedding) := by
        rw [mem_winSel_iff] at hx ⊢
        have : winEmb (0 + 1 + t * p) w' hwi ⟨(x : ℕ) - 1, hy⟩ =
            winEmb (t * p) χ.ω.width hwfull x := by
          apply Fin.ext; simp only [winEmb]
          have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
          omega
        rw [this]; exact hx
      rw [m3] at hmem
      rw [mem_winSel_iff] at hmem
      have : winEmb (0 + 1) w' hw0 ⟨(x : ℕ) - 1, hy⟩ = winEmb 0 χ.ω.width (by omega) x := by
        apply Fin.ext; simp only [winEmb]
        have : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext (by simpa using h))
        omega
      rwa [this] at hmem

end SkewRestorationClock.Operators
